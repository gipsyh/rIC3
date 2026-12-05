use crate::cli::cill::{CIll, utils::CIllStat};
use chrono::TimeDelta;
use giputils::{file::remove_if_exists, logger::with_log_level};
use log::LevelFilter;
use rIC3::{
    Engine, McResult,
    bmc::{BMC, BMCConfig},
    tracer::{WitnessChannelTracerRx, witness_channel_tracer},
};
use ratatui::crossterm::style::Stylize;
use rayon::iter::{IntoParallelIterator, ParallelIterator};
use std::time::Instant;

impl CIll {
    pub fn check_correct(&mut self) -> anyhow::Result<McResult> {
        println!("Checking Correctness");
        let bmc_start = Instant::now();
        let steps = [0, 1, 3, 5, 10, 15];
        let mut results: Vec<(McResult, WitnessChannelTracerRx)> =
            with_log_level(LevelFilter::Warn, || {
                steps
                    .into_par_iter()
                    .map(|step| {
                        let mut cfg = BMCConfig::default();
                        cfg.preproc.scorr = false;
                        cfg.preproc.frts = false;
                        if step == 0 {
                            cfg.end = 5;
                        } else {
                            cfg.time_limit = Some(if cfg!(debug_assertions) { 5 } else { 20 });
                            cfg.step = step;
                        }
                        let mut bmc = BMC::new(cfg, self.ts.clone());
                        let (wit_tx, wit_rx) = witness_channel_tracer();
                        bmc.add_tracer(Box::new(wit_tx));
                        let res = bmc.check()[0];
                        (res, wit_rx)
                    })
                    .collect()
            });
        results.retain(|(r, _)| r.is_sat());
        let min_res = results
            .into_iter()
            .min_by_key(|(r, _)| r.into_sat().unwrap());

        let trace = self.rp.path("cill/cex.rtrc");
        let term = self.rp.path("cill/term.ron");
        let tsym = self.rp.path("cill/tsym.ron");
        remove_if_exists(&trace)?;
        remove_if_exists(&term)?;
        remove_if_exists(&tsym)?;

        let mut stat = CIllStat::load(&self.rp)?;
        stat.bmc_time += TimeDelta::from_std(bmc_start.elapsed())?;
        stat.save(&self.rp)?;

        match min_res {
            Some((r, wit_rx)) => {
                let trace = wit_rx
                    .recv()
                    .unwrap()
                    .into_bl()
                    .unwrap()
                    .into_sat()
                    .unwrap();
                self.save_trace(&trace)?;
                let name = self.wsym.prop[trace.prop].clone();
                let name = name
                    .strip_prefix("invariants.")
                    .map(|s| s.to_string())
                    .unwrap_or(name);
                println!(
                    "{}",
                    format!(
                        "Found a CEX that violates {name}. Use the trace tools to inspect the waveform.",
                    )
                    .red()
                );
                Ok(r)
            }
            None => {
                println!("Correctness Checking Passed");
                Ok(McResult::Unknown(None))
            }
        }
    }
}
