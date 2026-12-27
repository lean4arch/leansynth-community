# Security policy

## Reporting a vulnerability

Use the repository's private vulnerability reporting channel under **Security → Report a vulnerability** if enabled. Check that your report is private before sending details. If that option is unavailable, ask the maintainers to enable private reporting in a new issue containing only the channel request. Keep the vulnerability, reproduction steps and attachments private.

Include the version, platform, entry point and impact. Use a small, redistributable reproducer. Omit secrets, nonpublic circuit designs, third-party technology files and URLs containing access tokens. Keep exploit details out of public issues, pull requests and CI logs while a fix is under review.

Maintainers should acknowledge privately, reproduce the problem in isolation, check the affected releases and coordinate a fix and disclosure with the reporter. Include a minimal reproducer and the affected release in the private report.

See [release privacy and research data](docs/privacy.md) for the reviewed inventory, offline checks, automation identity and limits of the review.

## Running LeanSynth

- Use the source or deployment archive from a trusted release. Verify the checksums against an independently trusted record where possible. A checksum from the same download site detects corruption but cannot authenticate the publisher.
- Use a dedicated writable workspace and an unprivileged account. Treat project files, SDC constraints, Tcl scripts, models, run directories and build dependencies as trusted inputs. Isolate third-party evaluation in a disposable environment without credentials.
- Keep the browser workspace local. Avoid binding it to a public network, forwarding it through a public proxy or sharing its session URL. Stop the server after use.
- Inspect logs, offline HTML reports, CSV exports, checkpoints and netlists before sharing. They can carry circuit names, implementation details or the design itself.
- Use the bundled interpreter only with the deployment for which it was built. When runtime components need a security update, rebuild and revalidate the package as a unit.
