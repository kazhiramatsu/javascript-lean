import Test262TypedImmutableSpeciesRealm

/-!
Filter traverses the typed input and retains the element at index zero.
The intermediate sink is a private list, before SpeciesConstructor.
Each callback receives the typed value, numeric index and original view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open TypedImmutableGate (Converted Prepared column length full)
open DataViews (Bytes zeros)

open TypedArrays.Immutable.Create (Produced)
open TypedArrays.Species (Arguments)
open SpeciesConstructor (ctorKey)

open ArrayCallback (Invocation Trail Progress indexValue)
open TypedArrays.Callback (Plan Traversal)

def answer (ix : Datum) : Option (Nat × Bool) := do
  let .number value := ix | none
  let n ← if value.strictEqual .posZero then some 0
    else if value.strictEqual (.ofNat 1) then some 1 else none
  return (n,!ix.truth)

theorem one : answer (.number (.ofNat 1)) = some (1,false) := by kernel_rfl

def visit (h : Memory) (arg : Invocation) : Option (Outcome State V) := do
  let ⟨.object 13,.primitive .undef,[_,.primitive ix,.object 0]⟩ := arg | none
  let (n,keep) ← answer ix
  return (.normal (ArrayCallback.boolean keep),{h with extra:=log h.extra (.visit n)})


def save (h : Memory) (_index : Nat) (v : V) : Option (Outcome State Unit) :=
  some (.normal (),{h with extra:={h.extra with kept:=h.extra.kept ++ [v]}})

def plan (a : Snapshot) : Plan State :=
  ⟨⟨fun _ i => some (a.value i),visit,save⟩,.filter,0,13,none,2,14⟩

def step (i : Nat) (x : Datum) : ArrayCallback.Event :=
  ⟨i,.normal (some (.primitive x)),some ⟨.object 13,.undef,[.primitive x,indexValue i,.object 0]⟩⟩

def retained (x : Datum) : State := ⟨[.visit 0],[.primitive x],none⟩
def collected (x : Datum) := log (retained x) (.visit 1)
def filtered (x y : Datum) : Trail State :=
  ⟨.normal (.object 14),point (collected x),[step 0 x,step 1 y]⟩

theorem invoked (x y : Datum) :
    visit (point (retained x)) ⟨.object 13,.undef,[.primitive y,indexValue 1,.object 0]⟩ =
      some (.normal (ArrayCallback.boolean false),point (collected x)) := by
  change (answer (.number (.ofNat 1))).bind (fun z =>
    some (Completion.normal (ArrayCallback.boolean z.2),point (log (retained x) (.visit z.1)))) = _
  rw [one];rfl

theorem traversal {e : Element} {le : Bool} {f : Factory} {x y : Datum} {a : Snapshot}
    (ready : Source e le [x,y] f a) :
    Traversal (plan a) (point {}) (plan a).loop.begin 0 (filtered x y) := by
  have first : (plan a).hooks.get (point {}) ((plan a).index 0) = some (.primitive x) :=
    congrArg some (ready.read 0 x rfl)
  have second : (plan a).hooks.get (point (retained x)) ((plan a).index 1) =
      some (.primitive y) := congrArg some (ready.read 1 y rfl)
  let kept : Progress := {outputIndex:=1}
  have tail : Traversal (plan a) (point (collected x)) kept 2
      ⟨.normal (.object 14),point (collected x),[]⟩ :=
    .done (Nat.not_lt_of_ge (Nat.le_refl _))
  have middleStep : (plan a).loop.present (point (retained x)) kept ((plan a).index 1)
      (.primitive y) = some (.normal (.more kept),point (collected x)) := by
    change (visit (point (retained x)) ⟨.object 13,.undef,[.primitive y,indexValue 1,.object 0]⟩).bind
      (fun out => Outcome.bind out fun ans t => (plan a).loop.result t kept 1 (.primitive y) ans) = _
    rw [invoked];rfl
  have middle := Traversal.more (q:=plan a) (s:=kept) (p:=1) (result:=.normal (.more kept))
    (by exact Nat.lt_succ_self _) second middleStep rfl tail
  exact Traversal.more (q:=plan a) (s:=(plan a).loop.begin) (p:=0)
    (result:=.normal (.more kept)) (Nat.zero_lt_succ _) first rfl rfl middle
end JsProof.Test262.TypedImmutableSpecies
