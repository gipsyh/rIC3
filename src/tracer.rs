use crate::{
    McCertificate, McResult, McState,
    utils::{CertIpcTx, LemmaIpcRx, LemmaIpcTx, StateIpcTx},
};
use derive_more::Deref;
use intertrait::{CastFrom, cast::CastBox};
use ipc_channel::TryRecvError;
use log::info;
use logicrs::LitVec;
use std::sync::mpsc::{self, Receiver, Sender};

pub trait TracerIf: Sync + Send + CastFrom {}

pub trait StateTracerIf: TracerIf {
    fn trace_state(&mut self, _prop: usize, _state: McState) {}
}

pub trait CertTracerIf: TracerIf {
    /// Trace cert
    fn trace_cert(&mut self, _c: &McCertificate) {}
}

pub trait LemmaTracerIf: TracerIf {
    /// Trace a lemma for a specific step (`Some(k)`) or for all steps (`None`).
    fn trace_lemma(&mut self, _inv: &LitVec, _k: Option<usize>) {}
}

/// Sender part of state channel tracer
pub struct StateChannelTracerSx(Sender<(usize, McState)>);

impl TracerIf for StateChannelTracerSx {}

#[intertrait::cast_to]
impl StateTracerIf for StateChannelTracerSx {
    fn trace_state(&mut self, prop: usize, state: McState) {
        let _ = self.0.send((prop, state));
    }
}

/// Receiver part of state channel tracer
#[derive(Deref)]
pub struct StateChannelTracerRx(Receiver<(usize, McState)>);

/// Create a state channel tracer pair (sender, receiver)
pub fn state_channel_tracer() -> (StateChannelTracerSx, StateChannelTracerRx) {
    let (tx, rx) = mpsc::channel();
    (StateChannelTracerSx(tx), StateChannelTracerRx(rx))
}

/// Sender part of witness channel tracer
pub struct WitnessChannelTracerSx(Sender<McCertificate>);

impl TracerIf for WitnessChannelTracerSx {}

#[intertrait::cast_to]
impl CertTracerIf for WitnessChannelTracerSx {
    fn trace_cert(&mut self, c: &McCertificate) {
        let _ = self.0.send(c.clone());
    }
}

/// Receiver part of witness channel tracer
#[derive(Deref)]
pub struct WitnessChannelTracerRx(Receiver<McCertificate>);

/// Create a witness channel tracer pair (sender, receiver)
pub fn witness_channel_tracer() -> (WitnessChannelTracerSx, WitnessChannelTracerRx) {
    let (tx, rx) = mpsc::channel();
    (WitnessChannelTracerSx(tx), WitnessChannelTracerRx(rx))
}

#[derive(Default)]
pub struct Tracer {
    state: Vec<Box<dyn StateTracerIf>>,
    cert: Vec<Box<dyn CertTracerIf>>,
    lemma: Vec<Box<dyn LemmaTracerIf>>,
}

impl Tracer {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_tracer(&mut self, tracer: Box<dyn TracerIf>) {
        match tracer.cast::<dyn StateTracerIf>() {
            Ok(t) => self.state.push(t),
            Err(tracer) => match tracer.cast::<dyn CertTracerIf>() {
                Ok(t) => self.cert.push(t),
                Err(tracer) => match tracer.cast::<dyn LemmaTracerIf>() {
                    Ok(t) => self.lemma.push(t),
                    Err(_) => panic!("unsupported tracer type"),
                },
            },
        }
    }

    pub fn trace_state(&mut self, prop: usize, state: McState) {
        for t in self.state.iter_mut() {
            t.trace_state(prop, state);
        }
    }

    pub fn need_cert(&self) -> bool {
        !self.cert.is_empty()
    }

    pub fn trace_cert(&mut self, c: &McCertificate) {
        for t in self.cert.iter_mut() {
            t.trace_cert(c);
        }
    }

    pub fn trace_lemma(&mut self, inv: &LitVec, k: Option<usize>) {
        for t in self.lemma.iter_mut() {
            t.trace_lemma(inv, k);
        }
    }
}

pub struct LogTracer {
    name: String,
}

impl LogTracer {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

impl TracerIf for LogTracer {}

#[intertrait::cast_to]
impl StateTracerIf for LogTracer {
    fn trace_state(&mut self, prop: usize, state: McState) {
        match state {
            McState::Waiting => (),
            McState::Running(Some(d)) => info!("{} checking prop {prop} at bound {d}", self.name),
            McState::Running(None) => info!("{} checking prop {prop}", self.name),
            McState::Finished(res) => match res {
                McResult::UNSAT => info!("{} proved prop {prop}", self.name),
                McResult::SAT(d) => {
                    info!(
                        "{} found a counterexample for prop {prop} at depth {d}",
                        self.name
                    )
                }
                McResult::Unknown(Some(d)) => {
                    info!(
                        "{} finished prop {prop} with unknown at bound {d}",
                        self.name
                    )
                }
                McResult::Unknown(None) => {
                    info!("{} finished prop {prop} with unknown", self.name)
                }
            },
        }
    }
}

impl TracerIf for StateIpcTx {}

#[intertrait::cast_to]
impl StateTracerIf for StateIpcTx {
    fn trace_state(&mut self, prop: usize, state: McState) {
        let _ = self.send((prop, state));
    }
}

impl TracerIf for CertIpcTx {}

#[intertrait::cast_to]
impl CertTracerIf for CertIpcTx {
    fn trace_cert(&mut self, c: &McCertificate) {
        let _ = self.send(c.as_bl().unwrap().clone());
    }
}

impl TracerIf for LemmaIpcTx {}

#[intertrait::cast_to]
impl LemmaTracerIf for LemmaIpcTx {
    fn trace_lemma(&mut self, inv: &LitVec, k: Option<usize>) {
        let _ = self.send((k, inv.clone()));
    }
}

impl ExtractorIf for LemmaIpcRx {
    fn extract_lemma(&mut self) -> Option<(Option<usize>, LitVec)> {
        match self.try_recv() {
            Ok(r) => Some(r),
            Err(TryRecvError::Empty) => None,
            _ => panic!(),
        }
    }
}

pub trait ExtractorIf: Send {
    fn extract_lemma(&mut self) -> Option<(Option<usize>, LitVec)>;
}
