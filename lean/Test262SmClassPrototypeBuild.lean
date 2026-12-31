import Test262SmClassPrototypeInspect

/-!
Check actual descriptor flags by read determinism. Allocate the ordinary expected object and its literal descriptor, convert the latter in ECMAScript field order, run DefineProperty and compare visible entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassPrototype
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)


theorem same_read {h t : Store} {j d f v x} (fresh : IntrinsicOwn.Fresh h t 0 j d)
    (has : IntrinsicOwn.contents d f = some v) (got : Indexed.read t j f.key = some x) :
    x = v :=
  Objects.Completion.normal.inj (Prod.mk.inj
    ((Indexed.get_data got deny).deterministic (fresh.read has deny))).1

theorem Inspected.actual {h i g p t o prototype w e c} (ok : Inspected h i g p t)
    (node : h.node i = some o)
    (own : o.own (key "prototype") = some (.data (.object prototype) w e c)) :
    g.writable = w ∧ g.configurable = c ∧ g.enumerable = e ∧ p = prototype := by
  obtain ⟨o',d,_,j,seen,found,_,fresh,x,y,z,value,_⟩ := ok
  cases Option.some.inj (seen.symm.trans node)
  cases Option.some.inj (found.symm.trans own)
  exact ⟨Values.Datum.flag.inj (Value.primitive.inj
          (same_read (f:=.writable) (v:=flag w) fresh rfl x)),
         Values.Datum.flag.inj (Value.primitive.inj
          (same_read (f:=.configurable) (v:=flag c) fresh rfl y)),
         Values.Datum.flag.inj (Value.primitive.inj
          (same_read (f:=.enumerable) (v:=flag e) fresh rfl z)),
         Value.object.inj (same_read (f:=.value) (v:=.object prototype) fresh rfl value)⟩

def literal (d : Data) (i : Nat) : Object :=
  {prototype:=some 0,properties:=[
    (key "writable",.fresh (flag d.writable)),
    (key "configurable",.fresh (flag d.configurable)),
    (key "enumerable",.fresh (flag d.enumerable)),
    (key "value",.fresh (.object i))]}

def support : Properties.Hooks Unit := ⟨deny,fun _ _ => false⟩

def requested (d : Data) (i : Nat) : Properties.Fields :=
  .full (.data (.object i) d.writable d.enumerable d.configurable)

def desiredHeap (h : Store) (i : Nat) (d : Data) : Store :=
  ((h.allocate {prototype:=some 0}).2.allocate (literal d i)).2

def create (h : Store) (i : Nat) (d : Data) : Option Store := do
  let m := desiredHeap h i d
  let (.normal fields,t) ← Properties.toDescriptor support m m.nodes.length
    (.object (h.nodes.length+1)) | none
  guard (decide (fields = requested d i))
  let (.normal _,u) ← Properties.applyOne .object t h.nodes.length (key "constructor") fields | none
  pure u

def Created (h : Store) (i : Nat) (d : Data) (u : Store) :=
  let m := desiredHeap h i d
  ∃ t, Properties.toDescriptor support m m.nodes.length (.object (h.nodes.length+1)) =
      some (.normal (requested d i),t) ∧
    ∃ x, Properties.Applies .object t h.nodes.length (key "constructor") (requested d i) (.normal x,u)

theorem create_iff {h i d u} : create h i d = some u ↔ Created h i d u := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,read,ok⟩ := unpack ok
    cases r with
    | normal fields =>
      obtain ⟨_,cmp,ok⟩ := unpack ok
      cases of_decide_eq_true (guarded cmp)
      obtain ⟨⟨r,v⟩,write,ok⟩ := unpack ok
      cases r with
      | normal x =>
        cases ok
        exact ⟨_,read,x,Properties.applyOne_iff.mp write⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,read,_,write⟩
    exact repack read (repack (held (decide_eq_true rfl)) (repack
      (Properties.applyOne_iff.mpr write) rfl))

theorem Created.defined {h i d u} (ok : Created h i d u) :
    let m := desiredHeap h i d
    Properties.defineProperty .object support m m.nodes.length (.object h.nodes.length)
      (key "constructor") (.object (h.nodes.length+1)) =
        some (.normal (.object h.nodes.length),u) := by
  obtain ⟨_,read,x,write⟩ := ok
  dsimp only
  rw [Properties.after_conversion read]
  cases write with
  | write source applied => exact Properties.applyOne_iff.mpr (.write source applied)

def observe (g : Goal) (d : Data) (h : Store) (i : Nat) : Option Store := do
  let (p,t) ← snapshot h i g
  let u ← create t i d
  let () ← deep u p t.nodes.length
  pure u

def Observed (g : Goal) (d : Data) (h : Store) (i : Nat) (u : Store) :=
  ∃ p t, Inspected h i g p t ∧ Created t i d u ∧ Deep u p t.nodes.length

theorem observe_iff {g d h i u} : observe g d h i = some u ↔ Observed g d h i u := by
  constructor
  · intro ok
    obtain ⟨⟨p,t⟩,read,ok⟩ := unpack ok
    obtain ⟨_,made,ok⟩ := unpack ok
    obtain ⟨⟨⟩,cmp,done⟩ := unpack ok
    cases done
    exact ⟨_,_,snapshot_iff.mp read,create_iff.mp made,deep_iff.mp cmp⟩
  · rintro ⟨_,_,read,made,cmp⟩
    exact repack (snapshot_iff.mpr read) (repack (create_iff.mpr made)
      (repack (deep_iff.mpr cmp) rfl))

end JsProof.Test262.SmClassPrototype
