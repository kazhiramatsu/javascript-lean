import ObjectStringConversion

/-! ECMA-262 (2025) §§7.3.3, 7.3.10 and 22.1.3.13–14,19–21,23.
The six String protocols share GetMethod. An absent method resumes
the intrinsic fallback. A called method returning undefined completes
the entire call, a distinct outcome. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Protocol

inductive Method where
  | matching | matchAll | replace | replaceAll | search | split
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Hook where
  | matching | matchAll | replace | search | split
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.hook : Method → Hook
  | .matching => .matching
  | .matchAll => .matchAll
  | .replace | .replaceAll => .replace
  | .search => .search
  | .split => .split

def Method.global : Method → Bool
  | .matchAll | .replaceAll => true
  | _ => false

structure Input where
  method : Method
  receiver : Value
  pattern : Value
  extra : Value := .undef
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.actuals (a : Input) := match a.method with
  | .matching | .matchAll | .search => [a.receiver]
  | .replace | .replaceAll | .split => [a.receiver,a.extra]

structure Ops (S : Type) where
  strings : Strings.Ops S
  symbol : Hook → SymbolId
  primitiveGet : Heap S → Value → Key → Option (Outcome S Value)

abbrev Result (S : Type) := Outcome S (Option Value)

variable {S A : Type}

def bind (source : Option (Outcome S A)) (k : A → Heap S → Option (Result S)) :=
  source.bind (fun value => Outcome.bind value k)

inductive Then (source : Option (Outcome S A)) (next : A → Heap S → Result S → Prop) :
    Result S → Prop where
  | raised : source = some (.throwValue e,t) → Then source next (.throwValue e,t)
  | error : source = some (.typeError,t) → Then source next (.typeError,t)
  | normal : source = some (.normal a,t) → next a t result → Then source next result

theorem bind_iff {src : Option (Outcome S A)} {result : Result S}
    {k : A → Heap S → Option (Result S)} {next : A → Heap S → Result S → Prop}
    (link : ∀ a t, k a t = some result ↔ next a t result) :
    bind src k = some result ↔ Then src next result := by
  constructor
  · intro ok
    cases first : src with
    | none => rw [first] at ok;cases ok
    | some out =>
      obtain ⟨v,t⟩ := out
      rw [first] at ok
      cases v with
      | throwValue => cases ok;exact .raised rfl
      | typeError => cases ok;exact .error rfl
      | normal a => exact .normal rfl ((link a t).mp ok)
  · intro ok
    cases ok with
    | raised step | error step => rw [step];rfl
    | normal step rest => rw [step];exact (link _ _).mpr rest

def key (ops : Ops S) (a : Input) : Key := .symbol (ops.symbol a.method.hook)

def getV (ops : Ops S) (h : Heap S) (a : Input) :=
  match a.pattern with
  | .object i => ops.strings.conversion.get h i (key ops a)
  | v => ops.primitiveGet h v (key ops a)

def invoke (ops : Ops S) (a : Input) (f : Value) (h : Heap S) : Option (Result S) :=
  if nullish f then some (.normal none,h)
  else if ops.strings.conversion.callable h f then
    (ops.strings.conversion.call h f a.pattern a.actuals).map (Outcome.map some)
  else some (.typeError,h)

inductive Invoked (ops : Ops S) (a : Input) (f : Value) (h : Heap S) : Result S → Prop where
  | absent : nullish f = true → Invoked ops a f h (.normal none,h)
  | invalid : nullish f = false → ops.strings.conversion.callable h f = false →
      Invoked ops a f h (.typeError,h)
  | called : nullish f = false → ops.strings.conversion.callable h f = true →
      ops.strings.conversion.call h f a.pattern a.actuals = some out →
      Invoked ops a f h (out.map some)

def fetch (ops : Ops S) (a : Input) (h : Heap S) :=
  bind (getV ops h a) (invoke ops a)

def Fetched (ops : Ops S) (a : Input) (h : Heap S) :=
  Then (getV ops h a) (Invoked ops a)

variable {ops : Ops S} {a : Input} {h : Heap S} {f : Value} {out : Result S}

theorem invoke_iff : invoke ops a f h = some out ↔ Invoked ops a f h out := by
  constructor
  · intro ok
    rw [invoke] at ok
    split at ok
    next yes => cases ok;exact .absent yes
    next no =>
      have present := Bool.eq_false_iff.mpr no
      split at ok
      next yes =>
        obtain ⟨_,call,rfl⟩ := Assign.map_some ok
        exact .called present yes call
      next bad => cases ok;exact .invalid present (Bool.eq_false_iff.mpr bad)
  · intro proof
    cases proof with
    | absent yes => rw [invoke,yes];rfl
    | invalid present bad => rw [invoke,present,bad];rfl
    | called present yes ran => rw [invoke,present,yes,ran];rfl

theorem fetch_iff : fetch ops a h = some out ↔ Fetched ops a h out :=
  bind_iff fun _ _ => invoke_iff

end JsProof.Objects.Strings.Protocol
