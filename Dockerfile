# Build from the verified Linux x86-64 deployment, with no network in the build steps.
FROM ubuntu:22.04@sha256:9040fa528ca1bf83869d9572c53fa2047335e980ac5606774b369d3363d97591
LABEL org.opencontainers.image.title="LeanSynth" org.opencontainers.image.version="1.8.0"
COPY . /opt/leansynth/
WORKDIR /opt/leansynth
RUN test -f SOURCE_MANIFEST.sha256 && sha256sum -c --quiet SHA256SUMS && ./leansynth doctor --strict && mkdir /work && chown 65532:65532 /work
ENV PATH="/opt/leansynth:$PATH" HOME="/tmp"
WORKDIR /work
USER 65532:65532
ENTRYPOINT ["/opt/leansynth/leansynth"]
CMD ["--version"]
