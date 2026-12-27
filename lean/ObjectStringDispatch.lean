import ObjectStringDispatchMethod

/-! §§22.1.3.14 and 22.1.3.20 also check RegExp flags before
getting the method. A primitive is never a RegExp. The two editions
share every step other than the initial gate on the pattern. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Protocol
open Values (Text)

inductive Edition where
  | es2025 | tc39_3009
  deriving Repr, Lean.ToExpr, DecidableEq

def eligible (edition : Edition) (v : Value) : Bool :=
  match edition with
  | .es2025 => !nullish v
  | .tc39_3009 => match v with | .object _ => true | _ => false

def flags : Key := .string [102,108,97,103,115]

variable {S : Type}

def inspect (ops : Ops S) (a : Input) (s : Text) (h : Heap S) : Option (Result S) :=
  if s.contains 103 then fetch ops a h else some (.typeError,h)

def render (ops : Ops S) (a : Input) (v : Value) (h : Heap S) : Option (Result S) :=
  if nullish v then some (.typeError,h)
  else bind (toText ops.strings h v) (inspect ops a)

def guardFlags (ops : Ops S) (a : Input) (i : ObjectId) (isRegExp : Bool) (h : Heap S) :=
  if isRegExp then bind (ops.strings.conversion.get h i flags) (render ops a)
  else fetch ops a h

def preflight (ops : Ops S) (a : Input) (h : Heap S) :=
  match a.pattern with
  | .object i =>
    if a.method.global then bind (ops.strings.isRegExp h (.object i)) (guardFlags ops a i)
    else fetch ops a h
  | _ => fetch ops a h

def run (edition : Edition) (ops : Ops S) (a : Input) (h : Heap S) : Option (Result S) :=
  if nullish a.receiver then some (.typeError,h)
  else if eligible edition a.pattern then preflight ops a h
  else some (.normal none,h)

def Inspected (ops : Ops S) (a : Input) (s : Text) (h : Heap S) (out : Result S) :=
  if s.contains 103 then Fetched ops a h out else out = (.typeError,h)

def Rendered (ops : Ops S) (a : Input) (v : Value) (h : Heap S) (out : Result S) :=
  if nullish v then out = (.typeError,h)
  else Then (toText ops.strings h v) (Inspected ops a) out

def Guarded (ops : Ops S) (a : Input) (i : ObjectId) (isRegExp : Bool)
    (h : Heap S) (out : Result S) :=
  if isRegExp then Then (ops.strings.conversion.get h i flags) (Rendered ops a) out
  else Fetched ops a h out

def Ready (ops : Ops S) (a : Input) (h : Heap S) (out : Result S) : Prop :=
  match a.pattern with
  | .object i =>
    if a.method.global then Then (ops.strings.isRegExp h (.object i)) (Guarded ops a i) out
    else Fetched ops a h out
  | _ => Fetched ops a h out

def Executed (edition : Edition) (ops : Ops S) (a : Input) (h : Heap S) (out : Result S) :=
  if nullish a.receiver then out = (.typeError,h)
  else if eligible edition a.pattern then Ready ops a h out
  else out = (.normal none,h)

variable {ops : Ops S} {a : Input} {h : Heap S} {out other : Result S} {edition : Edition}

theorem inspect_iff : inspect ops a s h = some out ↔ Inspected ops a s h out := by
  rw [inspect,Inspected]
  split
  · exact fetch_iff
  · exact Option.some.injEq .. |>.to_iff.trans eq_comm

theorem render_iff : render ops a v h = some out ↔ Rendered ops a v h out := by
  rw [render,Rendered]
  split
  · exact Option.some.injEq .. |>.to_iff.trans eq_comm
  · exact bind_iff (fun _ _ => inspect_iff)

theorem guard_iff : guardFlags ops a i b h = some out ↔ Guarded ops a i b h out := by
  rw [guardFlags,Guarded]
  split
  · exact bind_iff (fun _ _ => render_iff)
  · exact fetch_iff

theorem preflight_iff : preflight ops a h = some out ↔ Ready ops a h out := by
  rw [preflight,Ready]
  cases a.pattern with
  | object i =>
    dsimp only
    split
    · exact bind_iff (fun _ _ => guard_iff)
    · exact fetch_iff
  | _ => exact fetch_iff

theorem run_iff : run edition ops a h = some out ↔ Executed edition ops a h out := by
  rw [run,Executed]
  split
  · exact Option.some.injEq .. |>.to_iff.trans eq_comm
  · split
    · exact preflight_iff
    · exact Option.some.injEq .. |>.to_iff.trans eq_comm

theorem Executed.unique (first : Executed edition ops a h out)
    (second : Executed edition ops a h other) : out = other :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

end JsProof.Objects.Strings.Protocol
