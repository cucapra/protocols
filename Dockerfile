# Build some utilities.
FROM rust:1.100-trixie AS tools
RUN cargo install just
RUN cargo install --git https://github.com/Nikil-Shyamsunder/runt.git

FROM rust:1.100-trixie

# Install dependencies.
RUN apt-get -y update && apt-get install -y --no-install-recommends \
    git-lfs yosys hyperfine cloc curl
RUN curl -LsSf https://astral.sh/uv/install.sh | sh

# Add uv to the PATH
ENV PATH="/root/.local/bin:$PATH"

# Add tools.
COPY --from=tools /usr/local/cargo/bin/just /bin
COPY --from=tools /usr/local/cargo/bin/runt /bin

# Add the repository.
ADD . /src
WORKDIR /src
