import Test262SuppressionTargetRead

/-! Classify the precisely parsed Script by harness requirements. The proof follows actual execution in a fresh realm with Script declarations established before any initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

inductive Profile where
  | plain | properties | helper | host
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | basic (p : Basic)
  | rows (xs : List Row)
  | order (p : Order)
  | custom (supplied observed : Nat)
  | loop (xs : List Item)
  | remote (xs : List Message)
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program :=
  (Parse.basic ts).map Program.basic <|>
    (Parse.rows 12 ts).map Program.rows <|>
    (Parse.order ts).map Program.order <|>
    (Parse.custom ts).map (fun p => .custom p.1 p.2) <|>
    (Parse.loop ts).map Program.loop <|>
    (Parse.remote ts).map Program.remote

def allowed (k : Profile) : Program → Bool
  | .basic .helper => k == .helper
  | .basic (.frozen ..) | .basic (.prototype ..) => k == .properties
  | .remote _ => k == .host
  | .rows rs => !rs.isEmpty && rs.all fun r =>
      match r.action with
      | .inspect .. => k == .properties
      | _ => k == .plain
  | _ => k == .plain

def evaluate : Program → Option World
  | .basic p => applyBasic realm p
  | .rows rs => do
    let t ← ResourceStack.declare (rs.map Row.name) realm
    steps rs t
  | .order p => order realm p
  | .custom a b => custom realm a b
  | .loop xs => loop realm xs
  | .remote xs => remote xs

inductive Executed : Program → World → Prop
  | basic : applyBasic realm p = some t → Executed (.basic p) t
  | rows : ResourceStack.declare (rs.map Row.name) realm = some h →
      (∀ strict, ResourceStack.Introduced strict (rs.map Row.name) realm h) →
      Sequence rs h t → Executed (.rows rs) t
  | order : order realm p = some t → Executed (.order p) t
  | custom : custom realm a b = some t → Executed (.custom a b) t
  | loop : loop realm xs = some t → Executed (.loop xs) t
  | remote : remote xs = some t → Executed (.remote xs) t

theorem executed {p t} : evaluate p = some t ↔ Executed p t := by
  constructor
  · intro run
    cases p with
    | basic => exact .basic run
    | rows rs =>
      obtain ⟨h,declared,rest⟩ := Assign.bind_some_iff.mp run
      exact .rows declared (ResourceStack.declared declared) (sequenced.mp rest)
    | order => exact .order run
    | custom => exact .custom run
    | loop => exact .loop run
    | remote => exact .remote run
  · intro proof
    cases proof with
    | rows d _ r => exact Assign.bind_some_iff.mpr ⟨_,d,sequenced.mpr r⟩
    | basic ok | order ok | custom ok | loop ok | remote ok => exact ok

def verify (k : Profile) (p : Program) : Bool := allowed k p && (evaluate p).isSome

def Verified (k : Profile) (p : Program) : Prop :=
  allowed k p = true ∧ ∃ t, Executed p t

theorem verified {k p} : verify k p = true ↔ Verified k p := by
  constructor
  · intro ok
    have ⟨kind,run⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : evaluate p with
    | none => rw [hit] at run; cases run
    | some t => exact ⟨kind,t,executed.mp hit⟩
  · rintro ⟨kind,t,effect⟩
    rw [verify,kind,executed.mpr effect]
    rfl

def Accepted (k : Profile) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified k p

theorem proved {src header body : String} {ts : Tokens} {p : Program} {k : Profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (ok : verify k p = true) (strict : Bool) : Accepted k strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,syntaxOk,verified.mp ok⟩

def check := verify .plain
def Pass := Accepted .plain

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  proved (k := .plain) bind comment tokens syntaxOk ok strict

end JsProof.Test262.Suppression
