# Distribution, verification and installation

## Verify the release

The release tag and checksum file use a dedicated Ed25519 release key. Verify the public-key fingerprint through an independent channel before trusting a download. The SSH signature namespace for the checksum file is `leansynth-release`. Run these commands in a trusted checkout. Put all release attachments in `dist/`.

```sh
ssh-keygen -lf tools/release.pub
git -c gpg.ssh.allowedSignersFile="$PWD/tools/allowed_signers" verify-tag v1.8.0
ssh-keygen -Y verify -f tools/allowed_signers -I release@localhost \
  -n leansynth-release -s dist/SHA256SUMS.sig < dist/SHA256SUMS
(cd dist && sha256sum -c SHA256SUMS)
python3 -B tools/runtime_sources.py --check dist/LeanSynth-1.8.0-runtime-sources.tar
```

The signed file covers both source formats, the Linux archive, corresponding-source attachment, SPDX bill of materials, public key and build record. The build record distinguishes the repackaged, byte-identical native components from the freshly rebuilt source distribution. It is a project statement, without a hosted attestation level.

## Linux installation and Docker

Extract the Linux package and run `./demo` in its directory. To install into an empty, versioned directory without privileges, run `./python3 tools/install.py --prefix "$HOME/.local/opt"`. Add `$HOME/.local/opt/leansynth-1.8.0` to your shell path or use the full binary path. The installer checks the file manifest and the installed runtime before completing. Use a new prefix if the target already exists.

To build the container, use a **freshly extracted prebuilt directory** as the build context. The base is Ubuntu 22.04 for Linux amd64, pinned by digest. Load the base first for a fully offline build. The image runs as UID 65532 and needs a writable work directory for results.

```sh
docker build --network=none -t leansynth:1.8.0 .
docker run --rm --network=none --read-only --tmpfs /tmp leansynth:1.8.0 --version
docker run --rm --network=none --tmpfs /work:mode=1777 \
  --entrypoint /opt/leansynth/demo leansynth:1.8.0
```

## Third-party records and replacement

The project license covers original software. Technology notices and modifications are described in [THIRD_PARTY.md](../THIRD_PARTY.md). Keep all license texts and attributions. The Linux archive includes `runtime/components.tsv` with package versions, source package names, revisions and URLs. Runtime and Lean notices are in `LICENSES/runtime/` and `LICENSES/lean/`. The Linux runtime includes unmodified separate libraries. Its interpreter and libraries are distinct from the Python packages used for source CI.

Download `LeanSynth-1.8.0-runtime-sources.tar` alongside the Linux archive. It contains original archives, Debian patches and package descriptors for GCC 12.3.0-1ubuntu1~22.04.3 (libgfortran5 and libquadmath0) and XZ Utils 5.2.5-2ubuntu1.2 (liblzma5). The lock and retrieval instructions are in `tools/runtime_sources.py`. The matching Ubuntu GCC source comes from the 2026-04-01 snapshot. On Ubuntu, unpack the verified tar into an empty directory. Use `dpkg-source -x` on each .dsc with the Ubuntu keyring and build dependencies available. In each source tree, `dpkg-buildpackage -b -uc -us` builds the binary packages. See the included package build rules for required tools.

To test compatible modifications, unpack the relevant .deb with `dpkg-deb -x` and place the appropriate shared library under its original SONAME in a **separate writable copy** of `runtime/lib/`. The launcher searches that directory first. Retain notices, identify the modified files and rerun the deployment tests. Modified files will have new digests. No project license term restricts debugging permitted by the applicable upstream licenses. Rebuild the native executable using the pinned Lean toolchain, dependency revisions and `make lean` from the source edition. Check source availability and applicable terms again when a dependency changes.

## 中文说明

安装前从独立渠道核对发布公钥指纹，并验证标签、SHA256SUMS 的签名及附件摘要。运行时组件保持上游许可证，GCC、XZ 的对应源码、原始包和构建补丁以独立附件提供。Docker 构建上下文为解压后的 Linux 免编译包。新安装不会覆盖原有版本。
