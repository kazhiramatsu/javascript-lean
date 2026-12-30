import Test262SmStrictArrayRead
import ObjectArraySort
import ObjectArraySpeciesTrace
import ObjectArrayFromWrites
import ObjectDelete

/-!
Separate receiver, method, call and constructor identities. The source's own fields are restricted to integers and length. Only the pristine Array species getter can run, returning its receiver. All other hooks refuse to model a successful operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictArray
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

abbrev MaybeError := Option (Lock × ObjectId × Key)
abbrev Memory := Heap MaybeError
def callId := 2
def methodId := 3
def ctor := 5
def getter := 7

def hidden (x : ObjectId) := Descriptor.data (.object x) true false true
def fn : Object := {prototype:=some 1}

def initial (m : Method) (o : Object) : Memory :=
  let proto : Object := {prototype:=some root,properties:=[(key "call",hidden callId)]}
  let arr := (Arrays.build (some root) 0 []).put (key m.name) (hidden methodId)
  let c := {fn with properties:=[(key "prototype",.data (.object arrayProto) false false false),
    (ArraySpecies.speciesKey,.accessor (some getter) none false true)]}
  ⟨[{},proto,fn,fn,arr.put ArraySpecies.ctorKey (hidden ctor),c,o,fn],none⟩

def calls : Calls MaybeError := fun id receiver args h =>
  if id == getter && args.isEmpty then (.normal receiver,h) else (.throwValue .undef,h)

def access (h : Memory) (i : Nat) (k : Key) :=
  Objects.get calls h i k (.object i) h.nodes.length

def Reads (h : Memory) (i : Nat) (k : Key) (j : Nat) (t : Memory) :=
  Get calls h i k (.object i) h.nodes.length (.normal (.object j),t)

def Resolved (array : Bool) (m : Method) (h t : Memory) :=
  if array then Reads h source (key m.name) methodId t
  else ∃ u v, Reads h ctor (key "prototype") arrayProto u ∧
    Reads u arrayProto (key m.name) methodId v ∧ Reads v methodId (key "call") callId t

def seen (i j : ObjectId) (k : Key) (h : Memory) : Option Memory := do
  let (.normal (.object x),t) ← access h i k | none
  guard (x = j)
  pure t

theorem seen_iff {h i k j t} : seen i j k h = some t ↔ Reads h i k j t := by
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,read,rest⟩ := unpack ok
    cases result with
    | normal v =>
      cases v with
      | object x =>
        change (guard (x = j) >>= fun _ : Unit => some u) = some t at rest
        by_cases equal : x = j
        · subst j
          rw [guard,ite_eq_left rfl] at rest
          cases rest
          exact get_iff.mpr read
        · rw [guard,ite_eq_right equal] at rest; cases rest
      | _ => cases rest
    | _ => cases rest
  · intro ok
    unfold seen
    have hit : access h i k = some (.normal (.object j),t) := get_iff.mp ok
    exact repack hit (repack (x:=()) (by rw [guard,ite_eq_left rfl];rfl) rfl)

def reference (array : Bool) (m : Method) (h : Memory) : Option Memory :=
  if array then seen source methodId (key m.name) h else do
    let t ← seen ctor arrayProto (key "prototype") h
    let u ← seen arrayProto methodId (key m.name) t
    seen methodId callId (key "call") u

theorem reference_iff {arr m h t} : reference arr m h = some t ↔ Resolved arr m h t := by
  cases arr
  · constructor
    · intro ok
      obtain ⟨u,first,ok⟩ := unpack ok
      obtain ⟨v,second,last⟩ := unpack ok
      exact ⟨u,v,seen_iff.mp first,seen_iff.mp second,seen_iff.mp last⟩
    · rintro ⟨u,v,first,second,last⟩
      exact repack (seen_iff.mpr first) (repack (seen_iff.mpr second) (seen_iff.mpr last))
  · exact seen_iff

def fresh (h : Memory) (n : Nat) : Option (Outcome MaybeError ObjectId) :=
  Iteration.ArrayFrom.arrayTarget arrayProto h (some n)

def species (array : Bool) : ArraySpecies.Ops MaybeError where
  current := 0
  isArray h i := if i = source then some (.normal array,h) else none
  get := access
  kind _ i := if i = ctor then .array 0 else .other
  fresh := fresh
  construct h i n := if i = ctor then fresh h n else none

theorem create_splice {h : Memory}
    (a : Reads h source ArraySpecies.ctorKey ctor h)
    (b : Reads h ctor ArraySpecies.speciesKey ctor h) (n : Nat) :
    ArraySpecies.create (species true) h source n = fresh h n := by
  have read1 : (species true).get h source ArraySpecies.ctorKey = some (.normal (.object ctor),h) :=
    get_iff.mp a
  have read2 : (species true).get h ctor ArraySpecies.speciesKey = some (.normal (.object ctor),h) :=
    get_iff.mp b
  rw [ArraySpecies.selected (t:=h) (by rfl) read1,ArraySpecies.species_found (by rfl) read2]
  rfl

theorem borrowed_splice (h : Memory) (n : Nat) :
    ArraySpecies.create (species false) h source n = fresh h n :=
  ArraySpecies.non_array (t:=h) rfl n

end JsProof.Test262.SmStrictArray
