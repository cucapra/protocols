#!/usr/bin/env bash

# This script installs most dependencies required for our artifact.
# This script makes the following assumptions:
# - We assume that a package manager (Homebrew / apt-get) is installed locally, erroring and exiting if not
# - We assume that the user has Rust installed, erroring and exiting if not (we do this to avoid installing Rust globally on the user's machine).
# - Moreover, this script does not install Yosys: Yosys needs to be installed manually for reasons detailed in the README.

# Set exit code to non-zero if any command / any command in a pipeline fails 
set -euo pipefail

OS="$(uname -s)"

# Check whether a package manager is installed (Homebrew for macOs, apt-get for Linux)
# Error and exit immediately if no package manager is found 
# (We do this to avoid installing a package manager globally on the user's machine)
if [[ "$OS" == "Darwin" ]]; then
    if ! command -v brew &>/dev/null; then
        echo "ERROR: Homebrew not found, please install Homebrew first." >&2
        exit 1
    else
        echo "Homebrew already installed: $(brew --version | head -1)"
    fi
elif [[ "$OS" == "Linux" ]]; then
    if ! command -v apt-get &>/dev/null; then
        echo "ERROR: apt-get not found" >&2
        exit 1
    fi
    echo "Updating apt package lists..."
    sudo apt-get update -q
else
    echo "ERROR: Unsupported OS $OS" >&2
    exit 1
fi

# Error & exit immediately if Rust is not found 
# (We do this to avoid installing Rustup globally on the user's machine)
if ! command -v cargo &>/dev/null; then
    echo "ERROR: Rust not found, please first install it from https://rustup.rs" >&2
    exit 1
else
    echo "Cargo already installed: $(cargo --version)"
fi

# Check that Rust version matches current version requirement in cargo.toml (1.97)
REQUIRED_RUST="1.97"
CURRENT_RUST=$(rustc --version | awk '{print $2}')
if [[ "$(printf '%s\n' "$REQUIRED_RUST" "$CURRENT_RUST" | sort -V | head -1)" != "$REQUIRED_RUST" ]]; then
    echo "Rust $CURRENT_RUST is older than required version $REQUIRED_RUST, updating..."
    rustup update stable
fi

# Install uv (for Python dependencies / virtual environments)
if ! command -v uv &>/dev/null; then
    echo "Installing uv..."
    if [[ "$OS" == "Darwin" ]]; then
        brew install uv
    else
        curl -LsSf https://astral.sh/uv/install.sh | sh
        export PATH="$HOME/.local/bin:$PATH"
    fi
    # Check that uv is installed
    command -v uv
else
    echo "uv already installed: $(uv --version)"
fi

# Install just (for running Justfiles)
if ! command -v just &>/dev/null; then
    echo "Installing just..."
    if [[ "$OS" == "Darwin" ]]; then
        brew install just
    else
        cargo install just
    fi
else
    echo "Just already installed: $(just --version)"
fi

# Install custom fork of Runt (a snapshot testing tool)
if ! command -v runt &>/dev/null; then
    echo "Installing our fork of runt..."
    cargo install --git https://github.com/Nikil-Shyamsunder/runt.git
else
    echo "Runt already installed: $(runt --version 2>&1 | head -1)"
fi

# Install Hyperfine 
if ! command -v hyperfine &>/dev/null; then 
    echo "Installing Hyperfine..."
    if [[ "$OS" == "Darwin" ]]; then
        brew install hyperfine
    else
        sudo apt-get install -y hyperfine
    fi 
else
    echo "Hyperfine already installed: $(hyperfine --version 2>&1 | head -1)"
fi 

# Install cloc (for counting lines of code)
if ! command -v cloc &>/dev/null; then 
    echo "Installing cloc..."
    if [[ "$OS" == "Darwin" ]]; then
        brew install cloc
    else
        sudo apt-get install -y cloc
    fi 
else
    echo "cloc already installed: $(cloc --version 2>&1 | head -1)"
fi 

echo "Syncing Python dependencies..."
uv sync

# Install Git LFS (needed to obtain large .fst waveform files)
if ! command -v git-lfs &>/dev/null; then
    echo "Installing Git LFS (needed to obtain large waveform files)..."
    if [[ "$OS" == "Darwin" ]]; then
        brew install git-lfs
    else
        sudo apt-get install -y git-lfs
    fi
else
    echo "Git LFS already installed: $(git lfs version)"
fi

# Filepath for the waveform file for our largest Wishbone benchmark
ETHMAC_FST="examples/wishbone/ethmac.fst"

# Only do `git lfs pull` if we are currently inside a git checkout 
if git rev-parse --is-inside-work-tree &>/dev/null; then
    echo "Obtaining the large waveform file $ETHMAC_FST using Git LFS..."
    git lfs install
    git lfs pull
elif [[ $(wc -c < "$ETHMAC_FST") -gt 1000000 ]]; then
    echo "Large .fst waveform file $ETHMAC_FST is present already."
else 
    echo "ERROR: $ETHMAC_FST is missing!" >&2
    echo "To fix this, clone the artifact repo by running 'git clone --branch asplos27-artifact https://github.com/cucapra/protocols.git'," >&2
    echo "then follow the Git LFS instructions in the README." >&2
    exit 1
fi 

echo -e "\nMost dependencies installed. Now, install Yosys manually by following the README instructions."

