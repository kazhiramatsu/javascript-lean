import Test262SmStrictWritesCreate
import ObjectArrayInsideSet
import Test262NumberText

/-!
A materialized String wrapper has read-only length and UTF-16 element descriptors. Primitive string bases remain primitives through reference creation and are boxed inside the relevant algorithms. Below the existing length, ordinary indexed Set agrees with the exotic in-range operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictWrites
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

def realm : Boxing.Realm Unit := ⟨root,fun _ => some proto,fun u _ _ => u⟩
def stringWorld : Store := ⟨[{}, {prototype:=some root}],()⟩

def wrapper (s : Text) :=
  Assign.wrapper realm.wrapperPrototype (.primitive (.text s))

def build : Base → Option Store
  | .primitive _ => some stringWorld
  | .object (.string s) => do pure (stringWorld.allocate (← wrapper s)).2
  | .object (.ordinary t) => ordinary t
  | .object (.array t) => array t

theorem wrapped {s h} (ok : build (.object (.string s)) = some h) :
    ∃ o, wrapper s = some o ∧ h = (stringWorld.allocate o).2 ∧ h.node receiver = some o := by
  obtain ⟨o,w,hit⟩ := unpack ok
  cases hit
  exact ⟨o,w,rfl,stringWorld.node_allocate o⟩

def Base.value : Base → V
  | .primitive s => .primitive (.text s)
  | .object _ => .object receiver

def convert (h : Store) : V → Option (Outcome Unit Key)
  | .primitive (.number n) => do pure (.normal (.string (← NumberText.render n)),h)
  | _ => none

def props : Objects.Compound.Property.Hooks Unit := ⟨realm,calls,convert⟩

theorem numericKey {h n k t} (ok : convert h (.primitive (.number n)) = some (.normal k,t)) :
    t = h ∧ k = .string (NumberText.spelling n) ∧
      NumericText.toNumber (NumberText.spelling n) = some (NumberText.canonical n) := by
  obtain ⟨s,read,hit⟩ := unpack ok
  cases hit
  obtain ⟨eq,round⟩ := NumberText.render_iff.mp read
  exact ⟨rfl,congrArg _ eq.symm,eq.symm ▸ round⟩

-- Before admitting the property operations, independently require an
-- own data descriptor and, for the array projection, an in-range key.
def objectFor (b : Base) (h : Store) :=
  match b with
  | .primitive s => wrapper s
  | .object _ => h.node receiver

def inside (b : Base) (k : Key) (o : Object) : Option Unit :=
  match b with
  | .object (.array _) => do
    let j ← k.arrayIndex
    let (n,_) ← Arrays.lengthOf o
    guard (decide (j < n))
  | _ => some ()

def member (q : Query) (h : Store) : Option Unit := do
  let (.normal k,_) ← Objects.Compound.Property.key props h q.access.raw | none
  let o ← objectFor q.base h
  let some (.data ..) := o.own k | none
  inside q.base k o

theorem own {q h} (ok : member q h = some ()) :
    ∃ k u o v w e c, Objects.Compound.Property.key props h q.access.raw = some (.normal k,u) ∧
      objectFor q.base h = some o ∧ o.own k = some (.data v w e c) ∧ inside q.base k o = some () := by
  obtain ⟨⟨x,u⟩,key,ok⟩ := unpack ok
  cases x with
  | normal k =>
    obtain ⟨o,found,ok⟩ := unpack ok
    change (match o.own k with | some (.data ..) => inside q.base k o | _ => none) = _ at ok
    cases hit : o.own k with
    | none => rw [hit] at ok;cases ok
    | some d =>
      rw [hit] at ok
      cases d with
      | data v w e c => exact ⟨k,u,o,v,w,e,c,key,found,hit,ok⟩
      | accessor => cases ok
  | _ => cases ok

theorem exotic {h : Store} {o k a} (node : h.node receiver = some o)
    (valid : inside (.object (.array a)) k o = some ()) :
    ∃ j n w, k.arrayIndex = some j ∧ Arrays.lengthOf o = some (n,w) ∧ j < n ∧
      ∀ v fuel, Objects.set calls h receiver k v (.object receiver) fuel =
        Arrays.Inside.perform calls h receiver o n w k v fuel := by
  obtain ⟨j,idx,ok⟩ := unpack valid
  obtain ⟨⟨n,w⟩,len,lt⟩ := unpack ok
  have less : j < n := of_decide_eq_true (guarded lt)
  exact ⟨j,n,w,idx,len,less,fun v fuel => Arrays.Inside.ordinary node idx less w v calls fuel⟩

end JsProof.Test262.SmStrictWrites
