import ObjectIntlFilterEmpty

/-!
CoerceOptionsToObject(undefined) allocates an object with a null
prototype. Even a throwing Object.prototype.localeMatcher cannot be
reached. In the explicit primitive cases, ToObject supplies the actual
Boolean/String/Number/Symbol wrapper prototype and the inherited
getter receives the wrapper with no arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Filter
open Options (ascii)

def clean (m : Mode) := ((start m).allocate {}).2

structure Complete (m : Mode) (r : Request) (v : Value) (h : Memory) : Prop where
  consumed : canonical m (start m) r = some []
  returned : ∀ this choose, run m this r v choose = some (zero h)
  result : Created h

theorem finish {m r v i t h x}
    (prepared : LocaleEntry.prepare (ops m) (start m) v = some (.normal i,t))
    (read : Get (calls m) t i matcher (.object i) 3 (.normal x,h))
    (valid : method x = some (ascii "best fit")) : Complete m r v h := by
  refine ⟨noTags _ _,?_,created _⟩
  intro this choose
  rw [run,noTags]
  change applyFilter m v (start m) [] choose = _
  rw [applyFilter,prepared]
  dsimp only [Bind.bind, Option.bind,Outcome.bind]
  rw [get_iff.mp read]
  dsimp only [Bind.bind, Option.bind,Outcome.bind]
  rw [valid]
  rfl

structure Defaulted (m : Mode) (r : Request) : Prop where
  fresh : (start m).node (start m).nodes.length = none
  isolated : (clean m).node (start m).nodes.length = some {}
  absent : Get (calls m) (clean m) (start m).nodes.length matcher (.object (start m).nodes.length)
     3 (.normal .undef,clean m)
  complete : Complete m r .undef (clean m)
  quiet : (zero (clean m)).2.extra.getters = []

theorem defaulted (m : Mode) (r : Request) : Defaulted m r := by
  have node := Heap.node_allocate (start m) ({} : Object)
  have absent : Get (calls m) (clean m) (start m).nodes.length matcher
      (.object (start m).nodes.length) 3 (.normal .undef,clean m) :=
    ⟨none,.missing node rfl rfl,.absent⟩
  refine ⟨Heap.allocate_fresh _ {},node,absent,finish rfl absent rfl,?_⟩
  cases m <;> rfl

def obj (p : Primitive) : Object :=
  match p with
  | .truth => {prototype:=some 1}
  | .string => {prototype:=some 2,properties:=
      Assign.stringEntries 0 (ascii "test") ++
      [(Assign.lengthKey,.data (.primitive (.number (.ofNat 4))) false false false)]}
  | .seven => {prototype:=some 3}
  | .symbol => {prototype:=some 4}

def boxed (sym : SymbolId) (p : Primitive) : Memory :=
  { (after.allocate (obj p)).2 with extra:=remember {} 10 (p.value sym) }

def observed (sym : SymbolId) (p : Primitive) := log (boxed sym p) (.object 10)

structure Counted (sym : SymbolId) (p : Primitive) : Prop where
  boxedInput : Assign.freshBox prototypes remember after (p.value sym) =
    some (.normal 10,boxed sym p)
  wrapper : (boxed sym p).node 10 = some (obj p)
  payload : (boxed sym p).extra.slot = some (10,p.value sym)
  inherited : Get (calls .counted) (boxed sym p) 10 matcher (.object 10) 3
    (.normal best,observed sym p)
  invoked : calls .counted fn (.object 10) [] (boxed sym p) =
    (.normal best,observed sym p)
  complete : Complete .counted .empty (p.value sym) (observed sym p)
  exactlyOne : (zero (observed sym p)).2.extra.getters = [.object 10]

theorem counted (sym : SymbolId) (p : Primitive) : Counted sym p := by
  have box : LocaleEntry.prepare (ops .counted) (start .counted) (p.value sym) =
      some (.normal 10,boxed sym p) := by cases p <;> rfl
  have inherited : Get (calls .counted) (boxed sym p) 10 matcher (.object 10) 3
      (.normal best,observed sym p) := by cases p <;> exact get_iff.mpr (by rfl)
  exact ⟨(by cases p <;> rfl),rfl,rfl,inherited,rfl,finish box inherited rfl,rfl⟩

end JsProof.Objects.Intl.Filter
