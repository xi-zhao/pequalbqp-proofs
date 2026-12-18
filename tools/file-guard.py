#!/usr/bin/env python3
# Adapted from open-goat/pequalnp-proofs tools/pnp.sh (Apache License 2.0): the `tidy` comment remover and the
# public guard's file rules (format_py), joined into one standalone script. Changes: project renamed PEqualNP ->
# PEqualBQP; the allowed imports come from the command line instead of the lease state file; comments are removed
# from a private copy (the file on disk is not rewritten); Physlib's QuantumInfo modules may be imported.
#
#   python3 tools/file-guard.py <lean file> [allowed project module ...]
#
# Exit 0: the file passes the plain-file rules (nothing was built). Exit 1: REFUSED lines on stderr.
from collections.abc import Iterable
import os
import re
import sys
import unicodedata

MAX_FILE_BYTES = 512 * 1024
DEFAULT_ALLOWED_IMPORTS = ("PEqualBQP.Defs",)

WS = "\t\n\v\f\r \u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeff"
S = "[" + WS + "]"

_RAW_STR_RE = re.compile(r'r(#*)"')
_CHAR_LIT_RE = re.compile(r"'(\\[^']*|[^\\'])'")
_NON_NEWLINE_RE = re.compile(r"[^\r\n]")
_MANY_NL_RE = re.compile(r"\n{3,}")
_CTRL_RE = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")
_CRLF_RE = re.compile(r"\r?\n")
_INVIS_RE = re.compile(r"[\u200b-\u200f\u202a-\u202e\u2060-\u2069\ufeff]")
_OUTSIDE_PATH_RE = re.compile(
    r"lean/PEqualBQP/Outside/(L_[a-z0-9_]+|R_[a-z0-9_]+_[1-9][0-9]{0,2}|V_[a-z0-9_]+__k(0|[1-9][0-9]{0,3}))\.lean"
)
_OUTSIDE_SUFFIX_RE = re.compile(
    r"(?:^|.*/)(?:lean/)?(PEqualBQP/Outside/(L_[a-z0-9_]+|R_[a-z0-9_]+_[1-9][0-9]{0,2}|V_[a-z0-9_]+__k(0|[1-9][0-9]{0,3}))\.lean)$"
)
_IMPORT_LINE_RE = re.compile(r"import ([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*)[ \t]*")
_IMPORT_WORD_RE = re.compile(r"(^|[^A-Za-z0-9_])import([^A-Za-z0-9_]|$)")

B, A = r"(?<![A-Za-z0-9_])", r"(?![A-Za-z0-9_])"
LIM = r"set_option (maxRecDepth|maxHeartbeats|synthInstance\.maxSize|synthInstance\.maxHeartbeats) ([0-9]+)"
_LIM_IN_RE = re.compile(LIM + " in" + A)
_LIM_ONLY_RE = re.compile(S + "*" + LIM + S + "*")
_LIM_IN_LINE_RE = re.compile(LIM + r" in[ \t]*")
LIMIT_BOUNDS = {
    "maxRecDepth": (1, 4096),
    "maxHeartbeats": (1, 4_000_000),
    "synthInstance.maxSize": (1, 2048),
    "synthInstance.maxHeartbeats": (1, 200_000),
}


def _limit_in_bounds(opt: str, val_str: str) -> bool:
    lo, hi = LIMIT_BOUNDS[opt]
    val = int(val_str)
    return lo <= val <= hi


def _strip_valid_limits(line: str) -> str:
    return _LIM_IN_RE.sub(lambda m: "" if _limit_in_bounds(m.group(1), m.group(2)) else m.group(0), line)


def _valid_limit_line(line: str) -> bool:
    m = _LIM_IN_LINE_RE.fullmatch(line)
    return bool(m and _limit_in_bounds(m.group(1), m.group(2)))
_SORRY_WORD_RE = re.compile(r"\bsorry\b")
_LOCAL_SIMP_RE = re.compile(r"@\[(local )?simp\]")
_THM_LINE_RE = re.compile(S + r"*(@\[(local )?simp\] )?((private|protected) )?theorem ")
_TOP_OUTSIDE_THM_RE = re.compile(r"^theorem (PEqualBQP\.Outside\.[A-Za-z0-9_]+)(?![A-Za-z0-9_'!?.])", re.M)

FORB = re.compile(
    r'"|[«»]|simproc|builtin_|native|bv_decide|ofReduce|reduceNat|reduceBool|'
    + B + "(Lean|System|IO|Elab|Meta|Lake|FS|Process|EIO)" + A
    + r"|_root_|RealWorld|BaseIO|include_str|notation|[A-Za-z_][A-Za-z0-9_']*[A-Za-z0-9_']%|polyrith|initialize|run_cmd|run_tac|run_elab|run_meta|by_elab|"
    + B + "elab|" + B + "macro|" + B + "syntax" + A
    + "|" + B + "attribute" + A + "|" + B + "axiom" + A + "|" + B + "opaque" + A + "|unsafe|" + B + "partial" + A + "|sorry|" + B + "admit" + A
    + r"|#[a-z_][a-z_]{2,}|implemented_by|extern|`\([a-z]+\||\$\(|%\[|@\["
    + "|register_|declare_|lcProof|lcUnreachable|" + B + "infix|" + B + "prefix" + A + "|" + B + "postfix" + A
    + "|set_option|binder_predicate|unif_hint|^" + S + "*add_[A-Za-z0-9_]+|unseal|compile_inductive|irreducible_def|proof_wanted|mk_iff_of_inductive_prop"
)

RAW = set(
    '" « » $( %[ @[ `(tactic| `(term| `(command| `(conv| `(doElem| #eval #check #print #reduce #synth #exit #help #lint #guard #guard_msgs #find #simp #norm_num #conv #where #time #check_failure #adaptation_note simproc builtin_ native bv_decide ofReduce reduceNat reduceBool Lean System IO Elab Meta Lake FS Process EIO _root_ RealWorld BaseIO include_str notation polyrith initialize run_cmd run_tac run_elab run_meta by_elab elab macro syntax attribute axiom opaque unsafe partial sorry admit implemented_by extern register_ declare_ lcProof lcUnreachable infix prefix postfix set_option binder_predicate unif_hint unseal compile_inductive irreducible_def proof_wanted mk_iff_of_inductive_prop'.split()
)

ID = r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*"
_W = lambda ws: re.compile(r"(?<![A-Za-z0-9_.'!?])(?:" + ws + r")(?![A-Za-z0-9_'!?])")
SW = _W("namespace|section|end|mutual")
AT = _W("def|theorem|lemma|abbrev|instance|structure|class|inductive|coinductive|example|opaque|axiom|noncomputable|private|protected|partial|unsafe|variable|universe|attribute|export|deriving|alias|local|scoped|omit|include|mk_iff_of_inductive_prop")
_STRUCT_RE = re.compile("(?:(namespace) (" + ID + ")|(noncomputable section|section)(?: (" + ID + "))?|(end)(?: (" + ID + "))?|(mutual))[ \t]*")
_IMPORT_EXACT_RE = re.compile(r"import [^ \t]+")
_OPEN_IN_RE = re.compile(r"[ \t]in[ \t]+[^" + WS + "]")
_TOK_CHAR_RE = re.compile(r"[A-Za-z0-9._']")


def tok(x: object) -> str:
    """Truncate to 60 UTF-16 code units, replacing characters outside [A-Za-z0-9._'] with ?."""
    u = str(x).encode("utf-16-le", "surrogatepass")[:120]
    return "".join(
        chr(u[i]) if u[i + 1] == 0 and _TOK_CHAR_RE.fullmatch(chr(u[i])) else "?"
        for i in range(0, len(u), 2)
    )


def _uni(s: str) -> str:
    if s.isascii():
        return s
    return "".join(
        c if c < "\x80" else "a" if unicodedata.category(c)[0] == "L" else "0" if unicodedata.category(c)[0] == "N" else c
        for c in s
    )


def strip_comments(s: str, *, keep_pbqp_claims: bool = False, fail_unterminated: bool = False) -> tuple[str, bool]:
    """Remove Lean comments from source text without modifying strings or identifiers."""
    out: list[str] = []
    i = 0
    n = len(s)
    cut = False
    ident = lambda j: j >= 0 and (s[j].isalnum() or s[j] in "_'!?.")
    while i < n:
        c = s[i]
        if s.startswith("/-", i):
            start, depth, i = i, 1, i + 2
            while i < n and depth:
                if s.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif s.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth and fail_unterminated:
                raise ValueError("REFUSED: unterminated Lean block comment; no file was changed")
            out.append(_NON_NEWLINE_RE.sub(" ", s[start:i]))
            cut = True
            continue
        if s.startswith("--", i):
            start = i
            nl = s.find("\n", i)
            cr = s.find("\r", i)
            if nl < 0 and cr < 0:
                i = n
            elif nl < 0:
                i = cr
            elif cr < 0:
                i = nl
            else:
                i = min(nl, cr)
            if keep_pbqp_claims and (not start or s[start - 1] in "\r\n") and s.startswith("-- PBQP ", start):
                out.append(s[start:i])
            else:
                cut = True
            continue
        if c == "r" and not ident(i - 1):
            m = _RAW_STR_RE.match(s, i)
            if m:
                end = s.find('"' + m.group(1), m.end())
                end = n if end < 0 else end + 1 + len(m.group(1))
                out.append(s[i:end])
                i = end
                continue
        if c == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1])
            i = j + 1
            continue
        if c == "'" and not ident(i - 1):
            m = _CHAR_LIT_RE.match(s, i)
            if m:
                out.append(m.group(0))
                i = m.end()
                continue
        if c == "«":
            j = s.find("»", i)
            j = n if j < 0 else j + 1
            out.append(s[i:j])
            i = j
            continue
        out.append(c)
        i += 1
    return "".join(out), cut


def _tidy_for_rules(s: str, *, fail_unterminated: bool = False) -> str:
    raw_out, cut = strip_comments(s, keep_pbqp_claims=False, fail_unterminated=fail_unterminated)
    if not cut:
        return s
    t = _MANY_NL_RE.sub("\n\n", "\n".join(l.rstrip() for l in raw_out.split("\n"))).lstrip("\n")
    return t if t.endswith("\n") else t + "\n"


def guard_code(reason: str) -> str:
    """Map a check_source() failure reason to a canonical OpenGoat TRUTH 3 rejection class."""
    if not reason or reason == "OK":
        return "ok"
    low = reason.lower()
    if ("exceeds" in low and ("512 kib" in low or "limit" in low)) or "too-big" in low or "too big" in low:
        return "too-big"
    if '"sorry"' in low or re.search(r"\bsorry\b", low):
        return "sorry"
    if '"axiom"' in low or re.search(r"\baxiom\b", low):
        return "axiom"
    if "no theorem" in low or "must stand at the top level" in low:
        return "no-theorem"
    if "the one file must be lean/pequalbqp/outside/" in low or "not-a-project-module" in low:
        return "not-a-project-module"
    return "guard"


def _evaluate(
    text: str,
    rel: str | None,
    *,
    allowed_imports: Iterable[str],
    allow_sorry: bool = False,
    require_outside_path: bool = False,
    max_bytes: int = MAX_FILE_BYTES,
    fail_unterminated: bool = False,
) -> tuple[bool, list[str], tuple[str, str] | None, list[str]]:
    if isinstance(text, bytes):
        try:
            text = text.decode("utf-8")
        except UnicodeDecodeError:
            return False, [], ("the file is not UTF-8 text", "save the file as UTF-8 text"), []
    elif not isinstance(text, str):
        raise TypeError("text must be a str")

    try:
        raw_bytes = text.encode("utf-8")
    except UnicodeEncodeError:
        return False, [], ("the file is not UTF-8 text", "save the file as UTF-8 text"), []

    if len(raw_bytes) > max_bytes:
        return (
            False,
            [],
            (f"file size {len(raw_bytes)} bytes exceeds 512 KiB limit ({max_bytes} bytes)", "trim the proof file to at most 512 KiB"),
            [],
        )

    if require_outside_path and (not rel or not _OUTSIDE_PATH_RE.fullmatch(rel)):
        return (
            False,
            [],
            ("the one file must be lean/PEqualBQP/Outside/L_<gap>.lean (or R_<gap>_<n>.lean, n from 1 to 999, for a reduction; or V_<gap>__k<k>.lean for a value step)", ""),
            [],
        )

    t = _tidy_for_rules(text, fail_unterminated=fail_unterminated)
    t = t[1:] if t.startswith("\ufeff") else t
    if "\0" in t:
        return False, [], ("the file holds a NUL byte", "delete the NUL byte"), []
    if _CTRL_RE.search(_CRLF_RE.sub("", t)):
        return False, [], ("the file holds control characters", "delete the control characters (tabs and line breaks are fine)"), []
    if _INVIS_RE.search(t):
        return False, [], ("the file holds invisible or direction-changing characters", "delete the invisible characters"), []

    imp = set(allowed_imports)
    lines = [l[:-1] if l.endswith("\r") else l for l in t.split("\n")]
    problems: list[tuple[float, str]] = []
    note = lambda at, why: problems.append((at, why))

    i = 0
    th = 0
    imports_found: list[str] = []
    while i < len(lines) and (not lines[i].strip(WS) or _IMPORT_LINE_RE.fullmatch(lines[i])):
        n = lines[i].strip(WS) and lines[i].split(" ")[1].rstrip(" \t")
        if n:
            imports_found.append(n)
            if not (n == "Mathlib" or n.startswith("Mathlib.") or n == "QuantumInfo" or n.startswith("QuantumInfo.") or n in imp):
                note(
                    i + 1,
                    "line %d: import %s is not allowed (only Mathlib, QuantumInfo and the modules the gap lists)"
                    % (i + 1, tok(n)),
                )
        i += 1

    for k in range(i, len(lines)):
        if _IMPORT_WORD_RE.search(lines[k]):
            note(k + 1, 'line %d: the word "import" after the import lines (imports are plain lines at the top, one module each)' % (k + 1))

    for k, l in enumerate(lines):
        scrubbed = _SORRY_WORD_RE.sub("xxxxx", l) if allow_sorry else l
        scrubbed = _LOCAL_SIMP_RE.sub("", _strip_valid_limits(scrubbed))
        m = FORB.search(scrubbed)
        if m:
            w = m.group(0).strip(WS)
            h = ""
            if w.startswith("add_"):
                h = "; a line may not BEGIN with a name that starts with add_ (the library's commands do): if this is a lemma of yours used in a proof, put it after other text on the line or rename it"
            if _LIM_ONLY_RE.fullmatch(l):
                h = "; a limit option holds only for one declaration: write it as set_option <option> <value> in, directly before the declaration that needs it"
            if w == "set_option":
                lim_m = _LIM_IN_RE.search(l)
                if lim_m and not _limit_in_bounds(lim_m.group(1), lim_m.group(2)):
                    lo, hi = LIMIT_BOUNDS[lim_m.group(1)]
                    h = f"; {lim_m.group(1)} must be between {lo} and {hi} (0 disables resource limits)"
            if w == "bv_decide":
                h = "; bv_decide runs a SAT solver as the file builds, so use tactics the kernel checks alone, e.g. decide (small sizes), simp, omega, rfl"
            note(
                k + 1,
                'line %d: "%s" is not allowed in a proof file, in code or in a comment (no code that runs at build time, no new syntax, no string literals, no attributes but simp, no options but the four limits)%s'
                % (k + 1, w if w in RAW else tok(w), h),
            )
        th += bool(_THM_LINE_RE.match(l))

    if not th:
        note(float("inf"), "the file holds no theorem")

    mod: str | None = None
    red = False
    if rel and _OUTSIDE_PATH_RE.fullmatch(rel):
        mod = rel[5:-5].replace("/", ".")
        red = "/R_" in rel
    elif not require_outside_path:
        m_thm = _TOP_OUTSIDE_THM_RE.search(t)
        if m_thm:
            mod = m_thm.group(1)
            red = mod.rsplit(".", 1)[-1].startswith("R_")

    if mod is not None:
        own = lambda n: n == mod or n.startswith(mod + ".") or n == mod + "_aux" or n.startswith(mod + "_aux.")
        fix = "put every helper inside `namespace %s` ... `end %s`; only the imports and the theorem stay outside" % (mod, mod)
        if mod.endswith("_aux"):
            note(-1, "the file name may not end in _aux (that suffix names the helper namespace of another file)")
        stack: list[tuple[str, str | None]] = []
        thm = False
        thm_prefix_re = re.compile("theorem " + re.escape(mod) + r"(?![A-Za-z0-9_'!?.])")
        for k, l in enumerate(lines):
            code = l.rstrip(" \t")
            c2 = _uni(code)
            at = "line %d" % (k + 1)
            say = lambda why: note(k + 1, at + ": " + why)
            if not code.strip(WS):
                continue
            if SW.search(c2):
                m = _STRUCT_RE.fullmatch(c2)
                g = lambda j: m.group(j) and code[m.start(j):m.end(j)]
                if not m:
                    say("`namespace`, `section`, `end` and `mutual` must stand alone at the start of a line (not indented, nothing else on it); " + fix)
                elif thm:
                    say("nothing but the proof may follow the theorem %s; %s" % (mod, fix))
                elif m.group(1):
                    if red:
                        say("`namespace %s`; a reduction file holds its one theorem `theorem %s : T1 → ... → Tk → S` and nothing else, so it opens no namespace" % (tok(g(2)), mod))
                    elif not stack and not own(g(2)):
                        say("`namespace %s` at the top level; the only namespace allowed there is the file's own; %s" % (tok(g(2)), fix))
                    stack.append(("namespace", g(2)))
                elif m.group(3) or m.group(7):
                    if not stack:
                        say(("a section at the top level; open it inside the file's own namespace; " if m.group(3) else "`mutual` at the top level; ") + fix)
                    stack.append(("section", g(4)) if m.group(3) else ("mutual", None))
                else:
                    top = stack.pop() if stack else None
                    if not top:
                        say("`end` with nothing open to close; " + fix)
                    elif (g(6) is not None) if top[0] == "mutual" else g(6) != top[1]:
                        say("`end%s` does not name what it closes (%s)" % (" " + tok(g(6)) if g(6) else "", "`end` alone closes `mutual`" if top[0] == "mutual" else "write `end%s`" % (" " + tok(top[1]) if top[1] else "")))
            elif thm:
                w = AT.search(c2)
                if w:
                    say('"%s" after the theorem %s; nothing but its proof may follow it; %s' % (tok(w.group(0)), mod, fix))
            elif stack or _IMPORT_EXACT_RE.fullmatch(code) or _valid_limit_line(code):
                pass
            elif code.startswith("open ") or code.startswith("open\t"):
                if _OPEN_IN_RE.search(code):
                    say("an `open ... in` line must end with `in`, with the theorem on the next line; " + fix)
            elif thm_prefix_re.match(c2):
                thm = True
            else:
                say("a declaration or command outside the file's own namespace (at the top level only imports, `open` lines, the four limit options, `namespace %s` and `theorem %s` may stand); %s" % (mod, mod, fix))
        if not thm:
            note(float("inf"), "the theorem must stand at the top level, last, written with its full name: `theorem %s ...`; %s" % (mod, fix))

    if not problems:
        return True, [], None, imports_found

    whys = [w if len(w) <= 400 else w[:397] + "..." for _, w in sorted(problems, key=lambda x: x[0])]
    out: list[str] = []
    size = 0
    for w in whys:
        if out and (len(out) == 40 or size + 1 + len(w) > 5800):
            break
        out.append(w)
        size += (1 if len(out) > 1 else 0) + len(w)
    if len(out) < len(whys):
        out.append("... and %d more" % (len(whys) - len(out)))
    return False, out, None, imports_found


def check_source(
    text: str,
    filename: str = "proof.lean",
    *,
    allowed_imports: Iterable[str] | None = None,
    allow_sorry: bool = False,
    require_outside_path: bool = False,
    max_bytes: int = MAX_FILE_BYTES,
) -> tuple[bool, str]:
    """Validate Lean proof source text against plain-file guard rules without side effects."""
    rel: str | None = None
    norm = str(filename).replace("\\", "/")
    m = _OUTSIDE_SUFFIX_RE.match(norm)
    if m:
        rel = "lean/" + m.group(1)
    elif require_outside_path:
        lean_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lean")
        rel = "lean/" + os.path.relpath(os.path.abspath(filename), lean_dir).replace(os.sep, "/")

    ok, out, stop_msg, _ = _evaluate(
        text,
        rel,
        allowed_imports=DEFAULT_ALLOWED_IMPORTS if allowed_imports is None else allowed_imports,
        allow_sorry=allow_sorry,
        require_outside_path=require_outside_path,
        max_bytes=max_bytes,
    )
    if ok:
        return True, "OK"
    if stop_msg is not None:
        return False, stop_msg[0]
    return False, "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    raw_args = list(sys.argv[1:] if argv is None else argv)
    if not raw_args:
        print("usage: tools/file-guard.py <lean file> [allowed project module ...]", file=sys.stderr)
        return 3

    mode = raw_args.pop(0) if raw_args[0] in ("--tidy", "--draft") else None
    if not raw_args:
        sys.exit("missing proof path")
    src, *allowed = raw_args
    lean_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lean")
    rel = "lean/" + os.path.relpath(os.path.abspath(src), lean_dir).replace(os.sep, "/")

    sys.stdout.reconfigure(encoding="utf-8")
    try:
        s = sys.stdin.buffer.read().decode("utf-8") if mode else open(src, encoding="utf-8").read()
    except UnicodeDecodeError:
        print("REFUSED: the file is not UTF-8 text\n  fix: save the file as UTF-8 text", file=sys.stderr)
        return 1

    if mode == "--tidy":
        try:
            cleaned, _ = strip_comments(s, keep_pbqp_claims=True, fail_unterminated=True)
        except ValueError as exc:
            sys.exit(str(exc))
        sys.stdout.buffer.write(cleaned.encode("utf-8"))
        return 0

    try:
        ok, out, stop_msg, imports_found = _evaluate(
            s,
            rel,
            allowed_imports=allowed,
            allow_sorry=(mode == "--draft"),
            require_outside_path=True,
            fail_unterminated=bool(mode),
        )
    except ValueError as exc:
        sys.exit(str(exc))

    if ok:
        if os.environ.get("PBQP_LIST_IMPORTS") == "1":
            for mod_name in imports_found:
                print(mod_name)
        return 0

    if stop_msg is not None:
        why, fix = stop_msg
        print("REFUSED: " + why + ("\n  fix: " + fix if fix else ""), file=sys.stderr)
        return 1

    mod = rel[5:-5].replace("/", ".")
    fix_table = (
        ('" is not allowed', "take that word out of the line"),
        ("is not allowed (only Mathlib", "delete this import line"),
        ('the word "import"', "take the word import out of this line"),
        ("no theorem", "keep the theorem %s in the file" % mod),
    )
    for w in out:
        print("REFUSED: " + w + "".join("\n  fix: " + f for s_pat, f in fix_table if s_pat in w and "; " not in w), file=sys.stderr)
    print("not built: the project's checker refuses this file before any build, for the lines above", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
