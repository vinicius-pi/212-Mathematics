# Blueprint Website Deployment (Resolving Issue #7)

The earlier `docs/formalization-site` workflow attempted to run `doc-gen4` on full Mathlib dependency source links on a standard GitHub-hosted runner, which failed twice with `ENOMEM` (runs `44955840638` and `44956743678`).

## Lightweight Blueprint-Only Replacement

`.github/workflows/blueprint-site.yml` replaces that fragile build with a fast, low-memory **Blueprint-only** static site:

1. Builds `blueprint/src/web.tex` with `leanblueprint==0.0.20`, `plasTeX==3.1`, and `plastexdepgraph==0.0.5` (no `doc-gen4`, no Mathlib HTML generation).
2. Copies the tracked, already-verified `blueprint/src/print.pdf` alongside the HTML blueprint and dependency graph.
3. Emits a minimal `index.html` landing page linking to the HTML blueprint, dependency graph, `print.pdf`, and repository source.
4. Deploys via GitHub Pages (`workflow_dispatch` or push to `main` touching `blueprint/**`).

GitHub Pages must be set to **GitHub Actions** as its source before enabling deployment.
