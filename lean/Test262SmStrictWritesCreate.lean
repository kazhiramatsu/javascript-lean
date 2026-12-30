import Test262SmStrictWritesTarget
import ObjectCollectDescriptors

/-!
Object.defineProperty uses each freshly converted partial descriptor in order. Object.defineProperties takes its own-key snapshot and converts the whole bag before any indexed Array exotic definition. Neither path supplies defaults for omitted fields.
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

open Objects.Properties (Entries Fields collect collect_iff Collects)
abbrev Store := Heap Unit
def root := 0
def proto := 1
def receiver := 2
def bag := 6
def calls : Calls Unit := fun _ _ _ h => (.typeError,h)
def hooks : Objects.Properties.Hooks Unit := ⟨calls,fun _ _ => false⟩

def prop (s : String) (v : V) := (key s,Descriptor.fresh v)
def target (t : Table) (array : Bool) : Object :=
  if array then Arrays.build (some proto) 4
    [some (num t.a),some (num t.w),some (num t.c),some (num t.b)]
  else {prototype := some root,properties := [prop "all" (num t.a),prop "nowrite" (num t.w),
    prop "noconfig" (num t.c),prop "noble" (num t.b)]}

-- Attribute literals are independent objects without accessors. For the
-- sequential form they may be allocated in advance as none escapes.
def world (t : Table) (array : Bool) : Store :=
  ⟨[{},Arrays.build (some root) 0 [],target t array,
    {prototype:=some root,properties:=[prop "writable" (flag t.writable)]},
    {prototype:=some root,properties:=[prop "configurable" (flag t.configurable)]},
    {prototype:=some root,properties:=[prop "writable" (flag t.lastW),
      prop "configurable" (flag t.lastC)]},
    {prototype:=some root,properties:=[(indexKey 1,.fresh (.object 3)),
      (indexKey 2,.fresh (.object 4)),(indexKey 3,.fresh (.object 5))]}],()⟩

def defineOne (h : Store) (s : String) (i : Nat) : Option Store := do
  let (.normal obj,t) ← Objects.Properties.defineProperty .object hooks h h.nodes.length
    (.object receiver) (key s) (.object i) | none
  guard (decide (obj = .object receiver))
  pure t

def Defined (h : Store) (s : String) (i : Nat) (t : Store) :=
  ∃ d u a b, Objects.Properties.toDescriptor hooks h h.nodes.length (.object i) = some (.normal d,u) ∧
    d.valid = true ∧ u.node receiver = some a ∧ Objects.Properties.Applied a (key s) d b ∧
    t.node receiver = some b ∧ t = u.setNode receiver b

theorem defined {h s i t} (ok : defineOne h s i = some t) : Defined h s i t := by
  obtain ⟨⟨c,u⟩,call,hit⟩ := unpack ok
  cases c with
  | normal v =>
    obtain ⟨_,same,done⟩ := unpack hit
    cases done
    rw [of_decide_eq_true (guarded same)] at call
    exact Objects.Properties.successful_definition call
  | _ => cases hit

def ordinary (t : Table) : Option Store := do
  let a ← defineOne (world t false) "nowrite" 3
  let b ← defineOne a "noconfig" 4
  defineOne b "noble" 5

theorem ordinary_done {t h} (ok : ordinary t = some h) :
    ∃ a b, Defined (world t false) "nowrite" 3 a ∧ Defined a "noconfig" 4 b ∧
      Defined b "noble" 5 h := by
  obtain ⟨a,x,hit⟩ := unpack ok
  obtain ⟨b,y,z⟩ := unpack hit
  exact ⟨a,b,defined x,defined y,defined z⟩

def install : Entries → Store → Option Store
  | [],h => some h
  | (k,d)::xs,h => do
    let i ← k.arrayIndex
    let a ← h.node receiver
    let (n,w) ← Arrays.lengthOf a
    guard (decide (i < n))
    let b ← Arrays.element a n w k d
    install xs (h.setNode receiver b)

inductive Installed : Entries → Store → Store → Prop where
  | done : Installed [] h h
  | step : k.arrayIndex = some i → h.node receiver = some a → Arrays.lengthOf a = some (n,w) →
      i < n → Arrays.Element a n w k d b → Installed xs (h.setNode receiver b) t →
      Installed ((k,d)::xs) h t

theorem installed_iff {xs h t} : install xs h = some t ↔ Installed xs h t := by
  induction xs generalizing h with
  | nil => exact ⟨fun hit => (by cases hit;exact .done),fun proof => (by cases proof;rfl)⟩
  | cons p xs ih =>
    obtain ⟨k,d⟩ := p
    constructor
    · intro ok
      rw [install] at ok
      obtain ⟨i,key,ok⟩ := unpack ok
      obtain ⟨a,node,ok⟩ := unpack ok
      obtain ⟨⟨n,w⟩,len,ok⟩ := unpack ok
      obtain ⟨_,inside,ok⟩ := unpack ok
      obtain ⟨b,write,ok⟩ := unpack ok
      exact .step key node len (of_decide_eq_true (guarded inside)) (Arrays.element_iff.mp write) (ih.mp ok)
    · intro ok
      cases ok with
      | step key node len inside write tail =>
        rw [install]
        refine repack key (repack node (repack len (repack (x:=()) ?_
          (repack (Arrays.element_iff.mpr write) (ih.mpr tail)))))
        change guard (decide (_ < _)) = _
        rw [decide_eq_true inside];rfl

def array (t : Table) : Option Store := do
  let h := world t true
  let o ← h.node bag
  let (.normal ds,u) ← collect hooks h.nodes.length h bag o.ownKeys | none
  install ds u

theorem array_done {t h} (ok : array t = some h) :
    ∃ o ds u, (world t true).node bag = some o ∧
      Collects hooks (world t true).nodes.length bag (world t true) o.ownKeys (.normal ds,u) ∧
      Installed ds u h := by
  obtain ⟨o,bagSeen,ok⟩ := unpack ok
  obtain ⟨⟨c,u⟩,got,ok⟩ := unpack ok
  cases c with
  | normal ds => exact ⟨o,ds,u,bagSeen,collect_iff.mp got,installed_iff.mp ok⟩
  | _ => cases ok

end JsProof.Test262.SmStrictWrites
