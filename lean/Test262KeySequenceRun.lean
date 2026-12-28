import Test262KeySequenceStep

/-! The all-own loop needs no particular list of names. In addition
to the standard fresh input, its certificate covers any alternative
ordinary layout whose own keys fit in an Array. In particular, the
loop does not assume either choice for legacy function properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeySequence
open Objects
open KeyIteration (World API Setup)

inductive Goal where
  | allOwn
  | commands (xs : List Statement)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : List Setup
  source : String
  api : API
  goal : Goal
  deriving Repr, Lean.ToExpr

def standardFunction (name : String) : World :=
  let h := KeyIteration.initial
  let (i,t) := KeyIteration.makeFunction h
  let n := Assignments.ascii name
  let o : Object := { prototype := some KeyIteration.functionProto, properties := [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false true),
      (BoundInvocation.key "name",.data (.primitive (.text n)) false false true),
      (DescriptorScripts.prototypeKey,.data (.object h.nodes.length) true false false)] }
  KeyIteration.bindName (t.setNode i o) name i

def start (p : Program) : Option World :=
  match p.setup,p.goal with
  | [.declare x .fn],.allOwn => some (standardFunction x)
  | _,_ => do
    let h ← KeyIteration.prepare KeyIteration.initial p.setup
    let i ← KeyIteration.resolve h p.source
    guard (KeyIteration.allowed h i p.api)
    return h

def allStrings : API → Bool
  | .names => true
  | .keys => false

theorem selected_method (api : API) : api.method = Enumerate.methodOf (allStrings api) := by
  cases api <;> rfl

def Universal (api : API) : Prop :=
  ∀ (h : World) (i : ObjectId) (o : Object), h.node i = some o →
    o.ownKeys.length ≤ Arrays.maxLength →
    ∃ out j, Enumerate.Enumerates KeyIteration.ops h api.method (.object i) out ∧
      out.result = .normal j ∧
      Enumerate.NamesOwned out.heap i j o (Enumerate.stringsOf (allStrings api) o).length

theorem universal (api : API) : Universal api := by
  intro h i o node small
  rw [selected_method]
  exact Enumerate.exists_result node small

def allOwned (s : Frame) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,i =>
    match KeyIteration.read s.heap s.result (Assign.indexKey i) with
    | some (.primitive (.text key)) => KeyIteration.owns s.heap s.source (.string key) &&
        allOwned s n (i+1)
    | _ => false

def loop (s : Frame) : Bool := Id.run do
  let some array := s.heap.node s.result | return false
  let some (n,_) := Arrays.lengthOf array | return false
  return allOwned s n 0

def answer (s : Frame) : Goal → Bool
  | .allOwn => loop s
  | .commands cmds => (run s cmds).isSome

def Answered (s : Frame) (api : API) : Goal → Prop
  | .allOwn => Universal api ∧ loop s = true
  | .commands cmds => ∃ t, Steps s cmds t

theorem answer_sound {s goal} (api : API) (ok : answer s goal = true) :
    Answered s api goal := by
  cases goal with
  | allOwn => exact ⟨universal api,ok⟩
  | commands xs =>
    cases done : run s xs with
    | none => rw [answer,done] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp done⟩

def check (p : Program) : Bool := Id.run do
  let some h := start p | return false
  let some i := KeyIteration.resolve h p.source | return false
  let some out := KeyIteration.snapshot h i p.api | return false
  let .normal j := out.result | return false
  return answer ⟨out.heap,i,j,[]⟩ p.goal

def Verified (p : Program) : Prop :=
  ∃ h i o out j, start p = some h ∧ KeyIteration.resolve h p.source = some i ∧
    h.node i = some o ∧ Enumerate.Enumerates KeyIteration.ops h p.api.method (.object i) out ∧
    out.result = .normal j ∧
    Enumerate.NamesOwned out.heap i j o (Enumerate.stringsOf (allStrings p.api) o).length ∧
    Answered ⟨out.heap,i,j,[]⟩ p.api p.goal

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases begun : start p with
  | none => rw [begun] at ok;cases ok
  | some h =>
    rw [begun] at ok
    dsimp only at ok
    cases got : KeyIteration.resolve h p.source with
    | none => rw [got] at ok;cases ok
    | some i =>
      rw [got] at ok
      dsimp only at ok
      cases done : KeyIteration.snapshot h i p.api with
      | none => rw [done] at ok;cases ok
      | some out =>
        rw [done] at ok
        dsimp only at ok
        obtain ⟨present,ran⟩ := KeyIteration.snapshot_iff.mp done
        cases hit : h.node i with
        | none => rw [hit] at present;cases present
        | some o =>
          cases normal : out.result with
          | normal j =>
            rw [normal] at ok
            refine ⟨h,i,o,out,j,begun,got,hit,ran,normal,?_,answer_sound p.api ok⟩
            rw [selected_method] at ran
            exact Enumerate.projected_names hit ran normal
          | _ => rw [normal] at ok;cases ok

end JsProof.Test262.KeySequence
