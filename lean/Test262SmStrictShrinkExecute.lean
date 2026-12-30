import Test262SmStrictShrinkRead
import ObjectArrayBlockedLength
import Test262HarnessArrayCompare

/-!
Each call resets the same ordinary field, creates an independent array and publishes that receiver before the length assignment. The proven partial update is the same one used by both public assignment modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictShrink
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictArray (Seed Cells)
open TryCatch (World calls fetch property)
open Objects.Arrays

def arrayPrototype := HarnessSelf.initial.nodes.length
def start := (HarnessSelf.initial.allocate (Arrays.build (some 0) 0 [])).2
def out := start.nodes.length
def initial := (start.allocate {prototype:=some 0}).2
def field := key "array"

def literal (s : Seed) := Arrays.build (some arrayPrototype) s.cells.length s.slots

def assign (w : World) (x : V) : Option World := do
  let (.normal true,t) ← Objects.set calls w out field x (.object out) w.nodes.length | none
  pure t

theorem assigned {w x t} (ok : assign w x = some t) :
    Set calls w out field x (.object out) w.nodes.length (.normal true,t) := by
  obtain ⟨⟨c,u⟩,hit,rest⟩ := unpack ok
  cases c with
  | normal success =>
    cases success
    · cases rest
    · cases rest; exact set_iff.mpr hit
  | _ => cases rest

structure Change where
  id : Nat
  before : World
  after : World

def update (s : Seed) (n : Nat) (w : World) : Option Change := do
  guard s.array
  let t ← assign w (.primitive .null)
  let o ← Arrays.element (literal s) s.cells.length true (indexKey s.atIndex) s.lock.fields
  let (id,u) := t.allocate o
  let v ← assign u (.object id)
  let r ← Barrier.attempt v id n
  pure ⟨id,v,r⟩

structure Updated (s : Seed) (n : Nat) (w : World) (z : Change) : Prop where
  array : s.array = true
  setup : ∃ t o, Set calls w out field (.primitive .null) (.object out) w.nodes.length (.normal true,t) ∧
    Arrays.Element (literal s) s.cells.length true (indexKey s.atIndex) s.lock.fields o ∧
    z.id = t.nodes.length ∧ t.node z.id = none ∧ (t.allocate o).2.node z.id = some o ∧
    Set calls (t.allocate o).2 out field (.object z.id) (.object out) (t.allocate o).2.nodes.length
      (.normal true,z.before)
  blocked : Barrier.Evidence z.before z.id n z.after

theorem updated {s n w z} (hit : update s n w = some z) : Updated s n w z := by
  obtain ⟨_,array,hit⟩ := unpack hit
  obtain ⟨t,reset,hit⟩ := unpack hit
  obtain ⟨o,descriptor,hit⟩ := unpack hit
  obtain ⟨v,escape,hit⟩ := unpack hit
  obtain ⟨r,barrier,last⟩ := unpack hit
  cases last
  exact ⟨guarded array,⟨t,o,assigned reset,Arrays.element_iff.mp descriptor,rfl,
    t.allocate_fresh o,t.node_allocate o,assigned escape⟩,Barrier.evidence barrier⟩

theorem Updated.both {s n w z} (ok : Updated s n w z) (m : SetLength.Methods TryCatch.State) :
    SetLength.Invoked m z.id (.assign false (num n)) z.before (.normal (num n),z.after) ∧
    SetLength.Invoked m z.id (.assign true (num n)) z.before (.typeError,z.after) :=
  ok.blocked.both m

theorem Updated.retained {s n w z} (ok : Updated s n w z) :
    ∃ old changed k j d, z.before.node z.id = some old ∧ z.after.node z.id = some changed ∧
      k.arrayIndex = some j ∧ n ≤ j ∧ d.configurable = false ∧
      old.own k = some d ∧ changed.own k = some d ∧ Arrays.lengthOf changed = some (j+1,true) ∧
      (∀ q, eligible (j+1) q = true → changed.own q = none) := by
  obtain ⟨a,b,k,j,d,u,v,idx,bound,fixed,p,q,len,_,_,removed⟩ := ok.blocked.retains
  exact ⟨a,b,k,j,d,u,v,idx,bound,fixed,p,q,len,removed⟩

def Returned (a : Attempt) (z : Change) : V :=
  if a.returns then .object z.id else .undef

def Ended (strict : Bool) (a : Attempt) (z : Change) : Objects.Completion V :=
  if strict then .typeError else .normal (Returned a z)

def afterAssignment (a : Attempt) (z : Change) : Objects.Completion V → Objects.Completion V
  | .normal _ => .normal (Returned a z)
  | .throwValue e => .throwValue e
  | .typeError => .typeError

theorem Updated.returns {s w z} {a : Attempt} (ok : Updated s a.limit w z)
    (m : SetLength.Methods TryCatch.State) (strict : Bool) :
    ∃ result, SetLength.Invoked m z.id (.assign strict (num a.limit)) z.before (result,z.after) ∧
      afterAssignment a z result = Ended strict a z := by
  cases strict with
  | false => exact ⟨_,(ok.both m).1,rfl⟩
  | true => exact ⟨_,(ok.both m).2,rfl⟩

theorem return_skipped (a : Attempt) (z : Change) :
    Ended true {a with returns:=true} z = Ended true {a with returns:=false} z := rfl

end JsProof.Test262.SmStrictShrink
