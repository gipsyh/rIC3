use crate::{
    Engine, bmc::BMCConfig, cegar::CegarConfig, ic3::IC3Config, kind::KindConfig,
    mp::MultiPropConfig, polynexus::PolyNexusConfig, portfolio::PortfolioConfig,
    rlive::RliveConfig, wlbmc::WlBMCConfig, wlkind::WlKindConfig,
};
use clap::{ArgAction, Args, Parser};
use derive_more::{Deref, DerefMut};
use enum_as_inner::EnumAsInner;
use giputils::hash::{GHashMap, GHashSet};
use serde::{Deserialize, Serialize};
use std::{iter, time::Instant};
use strum::AsRefStr;

#[derive(Parser, Debug, Clone, Serialize, Deserialize)]
pub struct EngineConfigBase {
    /// Property IDs. If not specified, all properties are checked.
    #[arg(long = "prop", value_delimiter = ',', num_args = 1..)]
    pub prop: Vec<usize>,

    /// Start bound
    #[arg(long = "start", default_value_t = 0)]
    pub start: usize,

    /// Max bound to check
    #[arg(long = "end", default_value_t = usize::MAX)]
    pub end: usize,

    /// Step length
    #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u32).range(1..))]
    pub step: u32,

    /// Random seed
    #[arg(long, default_value_t = 0)]
    pub rseed: u64,

    /// Time limit in seconds
    #[arg(long)]
    pub time_limit: Option<u64>,
}

impl EngineConfigBase {
    pub fn check_multi_props(&self, num_prop: usize) -> bool {
        self.prop.len() > 1 || (self.prop.is_empty() && num_prop > 1)
    }

    pub fn time_limit_hit(&self, start: Instant) -> bool {
        self.remaining_time(start) == Some(0)
    }

    pub(crate) fn remaining_time(&self, start: Instant) -> Option<u64> {
        self.time_limit
            .map(|limit| limit.saturating_sub(start.elapsed().as_secs()))
    }

    pub fn validate<E: Engine>(&self, num_prop: usize) {
        assert!(
            self.start <= self.end,
            "start ({}) cannot be greater than end ({})",
            self.start,
            self.end
        );
        let mut seen = GHashSet::new();
        for &p in &self.prop {
            assert!(
                p < num_prop,
                "property ID {p} out of range (model has {num_prop} properties)"
            );
            assert!(seen.insert(p), "duplicate property ID {p}");
        }
        if !E::support_multi_prop() {
            assert!(
                !self.check_multi_props(num_prop),
                "current engine does not support solving multiple properties"
            );
        }
    }
}

impl Default for EngineConfigBase {
    fn default() -> Self {
        Self {
            prop: Vec::new(),
            start: 0,
            end: usize::MAX,
            step: 1,
            rseed: 0,
            time_limit: None,
        }
    }
}

#[derive(Parser, Clone, Debug, Serialize, Deserialize, AsRefStr, EnumAsInner, Deref, DerefMut)]
#[deref(forward)]
#[deref_mut(forward)]
pub enum EngineConfig {
    /// ic3
    IC3(IC3Config),
    /// k-induction
    Kind(KindConfig),
    /// bmc
    BMC(BMCConfig),
    /// word level bmc
    WlBMC(WlBMCConfig),
    /// word level k-induction
    WlKind(WlKindConfig),
    /// word level CEGAR with multiplier UF abstraction
    Cegar(CegarConfig),
    /// rlive (CAV'24 https://doi.org/10.1007/978-3-031-65627-9_12)
    Rlive(RliveConfig),
    /// Multi-Property (DATE'18 https://doi.org/10.23919/DATE.2018.8341977)
    MultiProp(MultiPropConfig),
    /// portfolio
    Portfolio(PortfolioConfig),
    /// polynexus: multi-property parallel engine
    Polynexus(PolyNexusConfig),
}

impl EngineConfig {
    pub fn is_wl(&self) -> bool {
        matches!(
            self,
            EngineConfig::WlBMC(_) | EngineConfig::WlKind(_) | EngineConfig::Cegar(_)
        )
    }
}

#[derive(Args, Clone, Debug, Serialize, Deserialize)]
pub struct PreprocConfig {
    /// disable preprocess
    #[arg(long = "preproc", action = ArgAction::Set, default_value_t = true)]
    pub preproc: bool,

    /// bounded variable elimination
    #[arg(long = "bve", action = ArgAction::Set, default_value_t = true)]
    pub bve: bool,

    /// function reduced transys
    #[arg(long = "frts", action = ArgAction::Set, default_value_t = true)]
    pub frts: bool,

    /// frts time limit in seconds
    #[arg(long = "frts-tl", default_value_t = 1000)]
    pub frts_tl: u64,

    /// scorr
    #[arg(long = "scorr", action = ArgAction::Set, default_value_t = true)]
    pub scorr: bool,

    /// scorr time limit in seconds
    #[arg(long = "scorr-tl", default_value_t = 200)]
    pub scorr_tl: u64,
}

impl Default for PreprocConfig {
    fn default() -> Self {
        Self {
            preproc: true,
            bve: true,
            frts: true,
            frts_tl: 1000,
            scorr: true,
            scorr_tl: 200,
        }
    }
}

#[derive(Default)]
pub struct WorkerConfigs {
    configs: GHashMap<String, String>,
}

impl WorkerConfigs {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_toml(toml: &str, config: &str) -> Self {
        let mut portfolio_config: GHashMap<String, GHashMap<String, String>> =
            toml::from_str(toml).unwrap();
        let Some(configs) = portfolio_config.remove(config) else {
            panic!("unknown worker config `{config}`");
        };
        Self { configs }
    }

    pub fn len(&self) -> usize {
        self.configs.len()
    }

    pub fn iter_args(&self, auto_rseed: bool) -> impl Iterator<Item = (String, String)> + '_ {
        self.configs
            .iter()
            .enumerate()
            .map(move |(idx, (name, args))| {
                let args = if auto_rseed {
                    format!("{args} --rseed {}", idx + 1)
                } else {
                    args.clone()
                };
                (name.clone(), args)
            })
    }

    pub fn iter(&self, auto_rseed: bool) -> impl Iterator<Item = (String, EngineConfig)> + '_ {
        self.iter_args(auto_rseed).map(|(name, args)| {
            let argv = iter::once("").chain(args.split_whitespace());
            let cfg = EngineConfig::try_parse_from(argv)
                .unwrap_or_else(|err| panic!("invalid worker config `{name}`: {err}"));
            (name, cfg)
        })
    }
}
