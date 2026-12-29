import Test262JSONForwardClaims
import Test262JSONOriginLinks

/-! Evaluate each closed call from its captured replacement bindings.
The initial nodes are checked after all actions and assertions. Later
calls can discard private results and wrapper objects, retaining every
observable binding with exactly the same identity and contents. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardReplace
open Objects
open Values (Text)
open GeneratorMeta (Store V)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open JSONForwardInputs (Capture Seed queue stable)
open JSONForwardEffects (Body State Input world Observed)
open JSONForwardClaims (Claim)
open JSONOrigin (Captured Complete Linked)

structure Block where
  source : Text
  keys : List Text
  insertion : Option Nat
  handler : Body
  claims : List Claim
  deriving Repr, Lean.ToExpr

structure Program where
  replacements : List Seed
  blocks : List Block
  deriving Repr, Lean.ToExpr

def arguments (base : Capture) (q : Block) : List Input :=
  if q.handler.shift then base.choices.map some else [none]

def keys (base : Capture) (arg : Input) (q : Block) : Option (List Text) :=
  match arg,q.insertion with
  | some input,some start => queue base input q.keys start
  | none,none => some q.keys
  | _,_ => none

def applyOne (base : Capture) (arg : Input) (q : Block) : Option Unit := do
  let expected ← keys base arg q
  let (root,h) ← JSONLive.parse base.heap q.source
  let f ← JSONOrigin.capture h root q.source
  let (.normal v,s) ← Reviver.start (world arg q.handler h) 64 f.edition 0
    (JSONReviver.initial h {pending := expected}) root | none
  guard (stable base.heap.nodes s.nodes)
  guard (q.claims.all (JSONForwardClaims.test s arg v))

def Ran (base : Capture) (arg : Input) (q : Block) :=
  ∃ expected root h f v s,
    keys base arg q = some expected ∧
    JSONGrammar.Valid q.source ∧ JSONAmbient.Actual base.heap q.source root h ∧
    Captured h root q.source f ∧ Complete h f.rows ∧ Linked h f.rows f.root ∧
    Reviver.Starts (world arg q.handler h) 64 f.edition 0
      (JSONReviver.initial h {pending := expected}) root (.normal v,s) ∧
    Observed arg q.handler h ∧
    (∀ i o, base.heap.node i = some o → s.node i = some o) ∧
    ∀ c ∈ q.claims, JSONForwardClaims.Saw s arg v c

theorem ran {base arg q} (ok : applyOne base arg q = some ()) : Ran base arg q := by
  unfold applyOne at ok
  obtain ⟨expected,seeded,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨root,h⟩,parsed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨f,recorded,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨answer,s⟩,steps,ok⟩ := bind_some_iff.mp ok
  cases answer with
  | throwValue | typeError => cases ok
  | normal v =>
    obtain ⟨_,frame,done⟩ := bind_some_iff.mp ok
    obtain ⟨grammar,actual⟩ := JSONLive.parsed parsed
    have records := JSONOrigin.captured recorded
    obtain ⟨closed,linked⟩ := records.complete
    exact ⟨expected,root,h,f,v,s,seeded,grammar,actual,records,closed,linked,
      Reviver.start_iff.mp steps,JSONForwardEffects.observed _ _ _,
      JSONForwardInputs.preserved (acceptedGuard frame),fun c mem =>
        JSONForwardClaims.observed ((Values.checked_all _ _).mp (acceptedGuard done) c mem)⟩

end JsProof.Test262.JSONForwardReplace
