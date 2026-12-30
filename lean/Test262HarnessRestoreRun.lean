import Test262HarnessRestoreInspect

/-!
Successful execution reuses the descriptor and key, with a fresh target
at each reset. Presence is tested on the resulting heap, separately from
a possible undefined value. Script mode does not change this closed
fragment or the independently evaluated property helper.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessRestore
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame asValue)
open DescriptorScripts (readKey requested)

structure Step where
  undo : Bool
  survives : Bool
  deriving Lean.ToExpr

structure Pair where
  input : Input
  first : Step
  second : Step
  want : Nat
  methods : Bool
  deriving Lean.ToExpr

inductive Program where
  | pair (p : Pair)
  | globalCheck (config expected : Bool)
  deriving Lean.ToExpr

def trial (h : Store) (d : ObjectId) (k : Key) (p : Step) : Option Frame := do
  let s ← install h d k
  let t ← verify s d p.undo
  let o ← t.h.node t.id
  guard (decide ((o.own t.name).isSome = p.survives))
  return t

def Trial (h : Store) (d : ObjectId) (k : Key) (p : Step) (t : Frame) :=
  ∃ s desc o, install h d k = some s ∧ h.node s.id = none ∧
    s.h.node d = some desc ∧ Probed s desc p.undo t ∧
    t.h.node t.id = some o ∧ (o.own t.name).isSome = p.survives

theorem trial_sound {h d k p t} (ok : trial h d k p = some t) : Trial h d k p t := by
  unfold trial at ok
  obtain ⟨s,fresh,rest⟩ := unpack ok
  obtain ⟨u,run,next⟩ := unpack rest
  obtain ⟨o,got,last⟩ := unpack next
  obtain ⟨_,test,eq⟩ := unpack last
  cases eq
  obtain ⟨desc,read,probes⟩ := verify_probes run
  exact ⟨s,desc,o,fresh,(fresh_target fresh).1,read,probes,got,of_decide_eq_true (guarded test)⟩

def configOnly (e : Bool) := normalObject.put (key "configurable") (.fresh (flag e))

def run : Program → Option Frame
  | .pair p => do
    let (d,h) ← construct p.input
    let k := keyOf p.input.symbol
    let a ← trial h d k p.first
    let b ← trial a.h d k p.second
    inspect b d p.want p.methods
  | .globalCheck config expected => do
    let s ← HarnessProbe.Base.init (.globalObject config)
    verifyWith s (configOnly expected) false

def Executed (u : Frame) : Program → Prop
  | .pair p =>
    let k := keyOf p.input.symbol
    ∃ d h a b, construct p.input = some (d,h) ∧ Trial h d k p.first a ∧
      Trial a.h d k p.second b ∧ Inspected b d p.want p.methods u
  | .globalCheck config expected =>
    ∃ s, HarnessProbe.Base.init (.globalObject config) = some s ∧
      Probed s (configOnly expected) false u

theorem executed {p u} (ok : run p = some u) : Executed u p := by
  cases p with
  | pair q =>
    rw [run] at ok
    obtain ⟨⟨d,h⟩,init,rest⟩ := unpack ok
    obtain ⟨a,first,next⟩ := unpack rest
    obtain ⟨b,second,last⟩ := unpack next
    exact ⟨d,h,a,b,init,trial_sound first,trial_sound second,inspected last⟩
  | globalCheck c e =>
    rw [run] at ok
    obtain ⟨s,init,probes⟩ := unpack ok
    exact ⟨s,init,probed probes⟩

def approved (p : Program) : Bool := (run p).isSome

end JsProof.Test262.HarnessRestore
