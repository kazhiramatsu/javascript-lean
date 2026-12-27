import Test262DataViewAccessRealm

/-! Built-in getter and method metadata come from separate sources.
The "get" entry of a returned descriptor names the getter function.
Its own name and length obey the ordinary built-in function defaults.
Descriptor inspection and invocation remain distinct observations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewAccess
open Objects DataViews

def Extracted (g : Getter) : Prop :=
  prototype.own (key g) = some (.accessor (some (address g)) none false true) ∧
    ∀ call : Calls Unit, let h : Heap Unit := ⟨[returned g],()⟩
      Get call h 0 getterKey (.object 0) 1 (.normal (.object (address g)),h) ∧
      Get call h 0 setterKey (.object 0) 1 (.normal .undef,h)

theorem extraction (g : Getter) : Extracted g := ⟨own g,extracted g⟩

def Rejected (g : Getter) (bare : Bool) (expected : DataViews.Error) : Prop :=
  (if bare then Extracted g ∧ ∀ h, call g (address g) .undef [] h = (.typeError,h)
   else Get (call g) heap DataViewDirect.prototype (key g)
     (.object DataViewDirect.prototype) 1 (.typeError,heap)) ∧
  invoke g (receiver bare) = .error .brand ∧ Failure.brand.error = expected

theorem rejected_iff :
    decide (Failure.brand.error = expected) = true ↔ Rejected g bare expected := by
  rw [decide_eq_true_eq]
  refine ⟨fun yes => ⟨?_,rejected _ _,yes⟩,fun ok => ok.2.2⟩
  cases bare
  · exact direct_get g
  · exact ⟨extraction g,ordinary_call g true⟩

def signature : DataViewBrand.Target → Properties.Method
  | .method op => DataViewTable.signature op
  | .getter g => ⟨["descriptor",DataViewTable.accessorKey g],"get",
      "get " ++ DataViewTable.accessorKey g,0⟩

def Bound : DataViewBrand.Target → Prop
  | .method op => DataViewTable.signature op ∈ Properties.standard "DataView"
  | .getter g => Extracted g

theorem bound (target : DataViewBrand.Target) : Bound target := by
  cases target with
  | method op => exact DataViewTable.listed op
  | getter g => exact extraction g

structure Claims where
  value : Option Properties.Expected
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Claims.statement (c : Claims) (target : DataViewBrand.Target) (property : String) :
    Properties.Statement :=
  let m := signature target
  ⟨m.owner ++ [m.key],property,c.value,c.writable,c.enumerable,c.configurable⟩

theorem metadata_iff {c : Claims} :
    (c.statement target property).check [signature target] = true ↔
      Bound target ∧ (c.statement target property).normal [signature target] := by
  rw [Properties.Statement.check_iff]
  exact ⟨fun ok => ⟨bound _,ok⟩,And.right⟩

def Inspected (g : Getter) (noSetter : Bool) (typeOf : Values.Text) : Prop :=
  Extracted g ∧ noSetter = true ∧ typeOf = Assignments.ascii "function" ∧
    ¬ Properties.Enumerates heap DataViewDirect.prototype (key g) ∧
    Properties.delete heap DataViewDirect.prototype (key g) = some (.normal true,deleted g) ∧
    (deleted g).node DataViewDirect.prototype = some (prototype.erase (key g)) ∧
    (prototype.erase (key g)).own (key g) = none

theorem inspected_iff :
    (noSetter && decide (typeOf = Assignments.ascii "function")) = true ↔
      Inspected g noSetter typeOf := by
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ok => ⟨extraction _,ok.1,ok.2,attributes _⟩,fun ok => ⟨ok.2.1,ok.2.2.1⟩⟩

def Claims.tagStatement (c : Claims) : Properties.Statement :=
  ⟨["DataView","prototype"],"Symbol.toStringTag",c.value,c.writable,c.enumerable,c.configurable⟩

def checkTag (text : Values.Text) (c : Claims) : Bool :=
  decide (text = Assignments.ascii "DataView") && (!c.writable &&
    (!c.enumerable && (c.configurable && c.tagStatement.expects tagValue)))

def Tagged (text : Values.Text) (c : Claims) : Prop :=
  text = Assignments.ascii "DataView" ∧ c.writable = false ∧ c.enumerable = false ∧
    c.configurable = true ∧ (∀ v, c.value = some v → v.value = tagValue) ∧
    ∀ (h : Heap Unit) (call : Calls Unit), let pair := h.allocate tagged
      Get call pair.2 pair.1 tag (.object pair.1) 1 (.normal tagValue,pair.2) ∧
      ∃ after, Properties.Probed call pair.2 pair.1 tag tagValue
        (TypedArrayBrands.string "unlikelyValue") false after

theorem tagged_iff : checkTag text c = true ↔ Tagged text c := by
  simp only [checkTag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Properties.Statement.expects_iff]
  exact ⟨fun ⟨t,w,e,k,v⟩ => ⟨t,w,e,k,v,tag_hidden⟩,fun ⟨t,w,e,k,v,_⟩ => ⟨t,w,e,k,v⟩⟩

end JsProof.Test262.DataViewAccess
