// Copyright 2026 Cornell University
// released under MIT License
// author: Kevin Laeufer <laeufer@cornell.edu>

use clap::*;
use protocols::frontend::Module;
use protocols::frontend::diagnostic::DiagnosticHandler;
use protocols::frontend::serialize::serialize_modules;
use protocols::frontend::symbol::SymbolTable;
use protocols::{frontend, transaction_frontend};
use rustc_hash::FxHashSet;

#[derive(Parser, Debug)]
struct Args {
    #[arg(
        short,
        long,
        value_name = "PROTOCOLS_FILE",
        help = "One or several protocol files."
    )]
    protocol: Vec<String>,

    /// Allow arguments to appear in while/if conditions
    #[arg(long)]
    allow_branch_on_arg: bool,

    #[command(subcommand)]
    command: Option<Cmds>,
}

#[derive(Subcommand, Debug)]
enum Cmds {
    /// Print out the constructs used in each protocol or transaction trace
    Constructs {
        #[arg(long)]
        transactions: Option<String>,
    },
    /// Prints out the protocols after the frontend processing
    Show {
        #[arg(long, help = "only include these modules")]
        include: Vec<String>,
    },
}

fn show(st: &SymbolTable, modules: &[Module], include: &[String]) {
    if include.is_empty() {
        serialize_modules(&mut std::io::stdout(), st, modules).unwrap();
    } else {
        let modules: Vec<_> = modules
            .iter()
            .filter(|m| include.contains(&m.name))
            .cloned()
            .collect();
        serialize_modules(&mut std::io::stdout(), st, &modules).unwrap();
    }
}

fn main() {
    // Parse CLI args
    let args = Args::parse();

    // we always parse and type check the protocol file
    let skip_static_step_fork_checks = false;
    let mut d = DiagnosticHandler::new(ColorChoice::Auto, false, true, false);
    let (st, modules) = frontend(
        &args.protocol,
        &mut d,
        skip_static_step_fork_checks,
        args.allow_branch_on_arg,
    )
    .unwrap();

    match args.command {
        None => {}
        Some(Cmds::Constructs { transactions }) => {
            let invoked: Option<FxHashSet<_>> = transactions.as_deref().map(|filename| {
                transaction_frontend(filename, &st, &modules[0].protos, &mut d)
                    .unwrap()
                    .into_iter()
                    .flatten()
                    .map(|(name, _)| name)
                    .collect()
            });
            for m in &modules {
                for p in &m.protos {
                    if invoked.as_ref().is_none_or(|names| names.contains(&p.name)) {
                        println!("{}: {}", p.name, p.used_constructs(&st));
                    }
                }
            }
        }
        Some(Cmds::Show { include }) => {
            show(&st, &modules, &include);
        }
    }
}
