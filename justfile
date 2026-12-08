# Helper recipes for zeta23 simplification verification.
# Pinned baseline commit: db8472ee0fe3ebea21765160a6e3a04f5eaba4c5

baseline := "db8472ee0fe3ebea21765160a6e3a04f5eaba4c5"
repo_dir := "/home/alsadi/proj/formal-math"
zeta_dir := "/home/alsadi/proj/formal-math/zeta23"

# Deterministic multi-metric report (tokens, non-ws chars, decls, statements, scaffolding, line-length, LoC)
count:
    #!/usr/bin/env python3
    import os, re, subprocess

    BASELINE = "{{baseline}}"
    REPO = "{{repo_dir}}"
    ZETA = "{{zeta_dir}}"
    SKIP_DIRS = {".lake", "docbuild"}

    TOK_RE = re.compile(r"[A-Za-z0-9_']+|[^\sA-Za-z0-9_']")
    DECL_RE = re.compile(
        r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
        r"(?:lemma|theorem|def|abbrev|structure|class|inductive|instance)\b"
    )
    STMT_RE = re.compile(r"\b(?:have|let|obtain|rcases|choose|set|refine|suffices)\b")
    SCAFF_KEYS = ("import", "open", "variable", "namespace", "section", "end", "universe")

    def strip_comments(s: str) -> str:
        out, i, depth, n = [], 0, 0, len(s)
        while i < n:
            if depth == 0 and s[i : i + 2] == "--":
                j = s.find("\n", i)
                i = n if j == -1 else j
            elif s[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif depth > 0 and s[i : i + 2] == "-/":
                depth -= 1
                i += 2
            elif depth == 0:
                out.append(s[i])
                i += 1
            else:
                if s[i] == "\n":
                    out.append("\n")
                i += 1
        return "".join(out)

    def init_acc():
        return dict(
            files=0, raw_lines=0, sloc=0, tokens=0, nonws=0,
            decls=0, stmts=0, imp_lines=0, scaff_lines=0, scaff_tokens=0,
            semicolons=0, lens=[],
        )

    def feed(acc, text: str):
        acc["files"] += 1
        acc["raw_lines"] += len(text.splitlines())
        code = strip_comments(text)
        acc["nonws"] += len(re.sub(r"\s+", "", code))
        acc["tokens"] += len(TOK_RE.findall(code))
        acc["decls"] += len(DECL_RE.findall(code))
        acc["stmts"] += len(STMT_RE.findall(code))
        acc["semicolons"] += code.count(";")
        for line in code.splitlines():
            s = line.strip()
            if not s:
                continue
            acc["sloc"] += 1
            acc["lens"].append(len(s))
            if s.startswith("import "):
                acc["imp_lines"] += 1
            for k in SCAFF_KEYS:
                if s == k or s.startswith(k + " "):
                    acc["scaff_lines"] += 1
                    acc["scaff_tokens"] += len(TOK_RE.findall(s))
                    break

    def summarize(acc):
        lens = sorted(acc["lens"])
        n = max(1, len(lens))
        acc["mean_len"] = sum(lens) / n
        acc["p90"] = lens[int(n * 0.90)]
        acc["p99"] = lens[int(n * 0.99)]
        acc["max_len"] = lens[-1] if lens else 0
        acc["gt120"] = sum(1 for x in lens if x > 120)
        acc["gt300"] = sum(1 for x in lens if x > 300)
        return acc

    def measure_fs(root: str):
        acc = init_acc()
        for dp, dns, fns in os.walk(root):
            dns[:] = [d for d in dns if d not in SKIP_DIRS]
            for fn in fns:
                if fn.endswith(".lean"):
                    with open(os.path.join(dp, fn), encoding="utf-8", errors="replace") as f:
                        feed(acc, f.read())
        return summarize(acc)

    def measure_git(rev: str):
        out = subprocess.check_output(
            ["git", "-C", REPO, "ls-tree", "-r", "--name-only", rev, "zeta23"],
            text=True,
        )
        files = [
            f for f in out.splitlines()
            if f.endswith(".lean") and not any(f"/{d}/" in f for d in SKIP_DIRS)
        ]
        p = subprocess.Popen(
            ["git", "-C", REPO, "cat-file", "--batch"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        raw_out, _ = p.communicate("".join(f"{rev}:{f}\n" for f in files).encode())
        acc = init_acc()
        pos = 0
        for _ in files:
            nl = raw_out.index(b"\n", pos)
            size = int(raw_out[pos:nl].decode().split()[2])
            body = raw_out[nl + 1 : nl + 1 + size].decode("utf-8", errors="replace")
            feed(acc, body)
            pos = nl + 1 + size + 1
        return summarize(acc)

    b = measure_git(BASELINE)
    c = measure_fs(ZETA)

    def row(label, k, is_float=False):
        bv, cv = b[k], c[k]
        pct = (100.0 * (cv - bv) / bv) if bv else 0.0
        if is_float:
            print(f"  {label:24s}: {bv:10.1f} -> {cv:10.1f}  ({pct:+6.2f}%)")
        else:
            print(f"  {label:24s}: {bv:10,d} -> {cv:10,d}  ({cv-bv:+9,d}, {pct:+6.2f}%)")

    print(f"=== zeta23/ vs pinned baseline {BASELINE[:12]} ===")
    print("[Primary — Real Proof Size (line-length-independent)]")
    row("Lean tokens (PRIMARY)", "tokens")
    row("Non-ws code chars", "nonws")
    row("Declarations", "decls")
    row("Proof bindings (stmts)", "stmts")
    print("[Structure & Scaffolding]")
    row("Files", "files")
    row("Import lines", "imp_lines")
    row("Scaffolding lines", "scaff_lines")
    row("Scaffolding tokens", "scaff_tokens")
    print("[Line Counts — valid ONLY if anti-packing gate passes]")
    row("Source LoC", "sloc")
    row("Raw lines", "raw_lines")
    print("[Anti-Packing Guardrails]")
    row("Semicolons (;)", "semicolons")
    row("Mean line length", "mean_len", is_float=True)
    row("p90 line length", "p90")
    row("p99 line length", "p99")
    row("Max line length", "max_len")
    row("Lines > 120 chars", "gt120")
    row("Lines > 300 chars", "gt300")

# Anti-packing style gate comparing working tree against baseline db8472
check-style:
    #!/usr/bin/env python3
    import os, subprocess, sys

    BASELINE = "{{baseline}}"
    REPO = "{{repo_dir}}"
    ZETA = "{{zeta_dir}}"
    SKIP_DIRS = {".lake", "docbuild"}

    def strip_comments(s: str) -> str:
        out, i, depth, n = [], 0, 0, len(s)
        while i < n:
            if depth == 0 and s[i : i + 2] == "--":
                j = s.find("\n", i)
                i = n if j == -1 else j
            elif s[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif depth > 0 and s[i : i + 2] == "-/":
                depth -= 1
                i += 2
            elif depth == 0:
                out.append(s[i])
                i += 1
            else:
                if s[i] == "\n":
                    out.append("\n")
                i += 1
        return "".join(out)

    def stats_from_texts(texts):
        lens, semis = [], 0
        for t in texts:
            code = strip_comments(t)
            semis += code.count(";")
            for l in code.splitlines():
                s = l.strip()
                if s:
                    lens.append(len(s))
        gt120 = sum(1 for x in lens if x > 120)
        gt300 = sum(1 for x in lens if x > 300)
        max_len = max(lens) if lens else 0
        mean_len = sum(lens) / max(1, len(lens))
        return gt120, gt300, max_len, mean_len, semis

    # baseline
    out = subprocess.check_output(["git", "-C", REPO, "ls-tree", "-r", "--name-only", BASELINE, "zeta23"], text=True)
    bfiles = [f for f in out.splitlines() if f.endswith(".lean") and not any(f"/{d}/" in f for d in SKIP_DIRS)]
    p = subprocess.Popen(["git", "-C", REPO, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    raw_out, _ = p.communicate("".join(f"{BASELINE}:{f}\n" for f in bfiles).encode())
    pos, btexts = 0, []
    for _ in bfiles:
        nl = raw_out.index(b"\n", pos)
        size = int(raw_out[pos:nl].decode().split()[2])
        btexts.append(raw_out[nl + 1 : nl + 1 + size].decode("utf-8", errors="replace"))
        pos = nl + 1 + size + 1
    b_gt120, b_gt300, b_max, b_mean, b_semis = stats_from_texts(btexts)

    # current
    ctexts = []
    for dp, dns, fns in os.walk(ZETA):
        dns[:] = [d for d in dns if d not in SKIP_DIRS]
        for fn in fns:
            if fn.endswith(".lean"):
                with open(os.path.join(dp, fn), encoding="utf-8", errors="replace") as f:
                    ctexts.append(f.read())
    c_gt120, c_gt300, c_max, c_mean, c_semis = stats_from_texts(ctexts)

    fails = []
    if c_gt120 > b_gt120 + 25:
        fails.append(f"lines > 120 chars: {c_gt120:,} (baseline {b_gt120:,}, limit {b_gt120+25:,})")
    if c_gt300 > b_gt300:
        fails.append(f"lines > 300 chars: {c_gt300:,} (baseline {b_gt300:,})")
    if c_max > max(b_max, 185):
        fails.append(f"max line length: {c_max:,} (baseline {b_max:,})")
    if c_mean > b_mean + 10.0:
        fails.append(f"mean line length: {c_mean:.1f} (baseline {b_mean:.1f}, limit {b_mean+10.0:.1f})")
    if c_semis > int(b_semis * 1.05):
        fails.append(f"semicolons: {c_semis:,} (baseline {b_semis:,}, limit {int(b_semis*1.05):,})")

    if fails:
        print("STYLE GATE FAILED (horizontal line-packing detected):")
        for msg in fails:
            print(f"  - {msg}")
        sys.exit(1)
    print(f"Style gate PASS (mean={c_mean:.1f}, max={c_max}, >120={c_gt120}, >300={c_gt300}, semicolons={c_semis:,}).")

# Verify zero edits to trusted/challenge files against pinned baseline
check-protected:
    git -C {{repo_dir}} diff --exit-code {{baseline}} -- \
      zeta23/Challenge.lean \
      zeta23/ChallengeDeps.lean \
      zeta23/Challenge/XiPrime.lean \
      zeta23/ChallengeDeps/XiPrime.lean \
      zeta23/comparator.json \
      zeta23/comparator-xiprime.json
    @echo "Protected files clean."

# Run Lean-specific ripwire lint on zeta23/Zeta23
lint:
    ripwire {{zeta_dir}}/Zeta23 --lint --lint-select=lean- --legend=compact

# Combined pre-commit gate
check-gate: check-protected check-style lint count
