import Test262KeyedAdderRealm

/-!
CreateArrayIterator values for a dense array of immutable length.
Each next reads length, fetches the live value when in range and
allocates the corresponding result. Decline any unexpected read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)
open Keyed.Constructor (Context Origin End)
open ObjectBox (World)

structure Engine where
  base : ObjectBox.State
  symbols : Symbols.Pool
  hook : Option Hook
  logs : Logs
  source : Source
  iterator : Option ObjectId := none
  index : Nat := 0
  pulls : Nat := 0
  calls : Nat := 0
  table : Keyed.Table := []
  thrown : Option (ObjectId × ErrorName) := none
  poison : Bool := false

abbrev Memory := Heap Engine
abbrev Response := Outcome Engine V

def project (h : Memory) : World := ⟨h.nodes,h.extra.base⟩
def bad (h : Memory) : Response :=
  (.throwValue .undef,{h with extra := {h.extra with poison := true}})

def start (h : Memory) (self : V) : Response :=
  match h.extra.source with
  | .iterable i _ =>
    if self = .object i ∧ h.extra.iterator = none then
      let (j,t) := h.allocate (Boxing.blank iteratorPrototype)
      (.normal (.object j),{t with extra := {t.extra with iterator := some j}})
    else bad h
  | _ => bad h

def read (h : Memory) (i n : Nat) : Option (Option V) := do
  KeyedTable.verifyRead (project h) i Assign.lengthKey (num n)
  if h.extra.index < n then
    return some (← ObjectBox.read (project h) i (Assign.indexKey h.extra.index))
  return none

def Read (h : Memory) (i n : Nat) (v : Option V) :=
  ClassBoxed.Data (project h) i Assign.lengthKey (num n) ∧
    match v with
    | none => ¬ h.extra.index < n
    | some item => h.extra.index < n ∧
      ClassBoxed.Data (project h) i (Assign.indexKey h.extra.index) item

def result (v : Option V) :=
  let o := KeyedTable.object.put Keyed.Constructor.valueKey (.fresh (v.getD .undef))
  o.put Keyed.Constructor.doneKey (.fresh (flag v.isNone))

def deliver (h : Memory) (v : Option V) : Response :=
  let (id,t) := h.allocate (result v)
  let ix := match v with | none => h.extra.index | some _ => h.extra.index+1
  let st := {t.extra with pulls := t.extra.pulls+1,index := ix}
  (.normal (.object id),{t with extra := st})

def resume (h : Memory) (self : V) : Response :=
  match h.extra.iterator,h.extra.source with
  | some j,.iterable i n =>
    if self = .object j then
      match read h i n with
      | some item => deliver h item
      | none => bad h
    else bad h
  | _,_ => bad h

theorem read_sound {h : Memory} {i n : Nat} {v : Option V}
    (ok : read h i n = some v) : Read h i n v := by
  obtain ⟨⟨⟩,found,rest⟩ := unpack ok
  refine ⟨KeyedTable.verify_iff.mp found,?_⟩
  by_cases lt : h.extra.index < n
  · rw [ite_eq_left lt] at rest
    obtain ⟨_,item,done⟩ := unpack rest
    cases done;exact ⟨lt,ClassBoxed.data_iff.mp item⟩
  · rw [ite_eq_right lt] at rest
    cases rest;exact lt

theorem done (h : Memory) :
    (deliver h none).2.extra.index = h.extra.index ∧
      (deliver h none).2.extra.pulls = h.extra.pulls+1 := ⟨rfl,rfl⟩

theorem item (h : Memory) (v : V) :
    (deliver h (some v)).2.extra.index = h.extra.index+1 ∧
      (deliver h (some v)).2.extra.pulls = h.extra.pulls+1 := ⟨rfl,rfl⟩

theorem resumed {h : Memory} {self : V} (ok : (resume h self).2.extra.poison = false) :
    ∃ j i n v, h.extra.iterator = some j ∧ self = .object j ∧
      h.extra.source = .iterable i n ∧ Read h i n v ∧ resume h self = deliver h v := by
  unfold resume at ok ⊢
  cases saved : h.extra.iterator <;> cases source : h.extra.source <;>
    rw [saved,source] at ok <;> try cases ok
  rename_i j i n
  dsimp only at ok ⊢
  by_cases receiver : self = .object j
  · rw [receiver,ite_eq_left rfl] at ok
    cases step : read h i n with
    | none => rw [step] at ok;cases ok
    | some v =>
      refine ⟨j,i,n,v,rfl,receiver,rfl,read_sound step,?_⟩
      rw [receiver,ite_eq_left rfl]
  · rw [ite_eq_right receiver] at ok;cases ok
end JsProof.Test262.KeyedAdder
