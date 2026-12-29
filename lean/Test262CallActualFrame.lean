import Test262CallActualRead

/-!
Frame length and slot theorems for arbitrary actual lists and distinct, simple parameters. A link is live in sloppy mode only for an existing actual with a formal. The returned object projects the length and indexed properties. The prototype premise in indexedRead is essential for an absent slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActual
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single Collected reference)
open GeneratorMeta (num unpack repack fn ascii key)
open Objects.Arguments (size visible atIndex Binding initial_length initial_index)
open Objects.Assign (indexKey lengthKey)

structure Frame where
  strict : Bool
  arity : Nat
  values : List V

def Frame.argument (f : Frame) (i : Nat) := atIndex f.values i
def Frame.linked (f : Frame) (i : Nat) :=
  !f.strict && decide (i < f.arity) && (f.argument i).isSome
def Frame.parameter (f : Frame) (i : Nat) : Binding :=
  ⟨(f.argument i).getD .undef,f.linked i⟩
def Frame.object (f : Frame) := visible GeneratorMeta.objectProto f.values

theorem lengthDescriptor (f : Frame) :
    f.object.own lengthKey = some (size f.values.length) := initial_length ..

theorem mapped {f : Frame} {i : Nat} (small : f.values.length ≤ Objects.Arrays.maxLength)
    (idx : i < Objects.Arrays.maxLength) :
    (f.parameter i).coherent (f.object.own (indexKey i)) := by
  rw [Frame.object,initial_index _ _ _ small idx]
  intro live
  change (!f.strict && decide (i < f.arity) && (atIndex f.values i).isSome) = true at live
  have present := (Bool.and_eq_true ..).mp live |>.2
  unfold Frame.parameter Frame.argument
  cases actual : atIndex f.values i with
  | none => rw [actual] at present; cases present
  | some v => exact ⟨true,true,rfl⟩

theorem strictSnapshot (xs : List V) (arity i : Nat) :
    (Frame.mk true arity xs).linked i = false := rfl

theorem missingLink {f : Frame} {i} (missing : f.argument i = none) :
    f.parameter i = ⟨.undef,false⟩ := by
  rw [Frame.parameter,Frame.linked,missing]
  cases f.strict <;> cases decide (i < f.arity) <;> rfl

abbrev Store := Heap (List (ObjectId × Frame))

theorem lengthRead {f : Frame} {h : Store} {i}
    (node : h.node i = some f.object) (call : Objects.Calls (List (ObjectId × Frame))) :
    Objects.Get call h i lengthKey (.object i) 1 (.normal (num f.values.length),h) :=
  ⟨_,.own node (lengthDescriptor f),.data⟩

theorem indexedRead {f : Frame} {h : Store} {i n}
    (node : h.node i = some f.object)
    (small : f.values.length ≤ Objects.Arrays.maxLength) (idx : n < Objects.Arrays.maxLength)
    (clean : h.node GeneratorMeta.objectProto = some {})
    (call : Objects.Calls (List (ObjectId × Frame))) :
    Objects.Get call h i (indexKey n) (.object i) 2
      (.normal ((f.argument n).getD .undef),h) := by
  have own := initial_index GeneratorMeta.objectProto _ _ small idx
  unfold Frame.argument
  cases slot : atIndex f.values n with
  | none =>
    rw [slot] at own
    exact ⟨_,.parent node own rfl (.missing clean rfl rfl),.absent⟩
  | some v =>
    rw [slot] at own
    exact ⟨_,.own node own,.data⟩

def functionId := GeneratorMeta.intrinsicHeap.nodes.length

def start (p : Program) : Store :=
  {nodes := GeneratorMeta.intrinsicHeap.nodes ++
    [fn GeneratorMeta.functionProto "f_arg" p.arity],extra := []}

theorem declared (p : Program) (call : Objects.Calls (List (ObjectId × Frame))) :
    Objects.Get call (start p) functionId lengthKey (.object functionId) 1
      (.normal (num p.arity),start p) :=
  ⟨_,.own (o:=fn GeneratorMeta.functionProto "f_arg" p.arity) rfl
    (d:=.data (num p.arity) false false true) rfl,.data⟩

def enter (h : Store) (f : Frame) : ObjectId × Store :=
  let (i,t) := h.allocate f.object
  (i,{t with extra := (i,f)::h.extra})

theorem entered (h : Store) (f : Frame) :
    h.node (enter h f).1 = none ∧ (enter h f).2.node (enter h f).1 = some f.object ∧
    (enter h f).2.extra = ((enter h f).1,f)::h.extra :=
  ⟨h.allocate_fresh f.object,h.node_allocate f.object,rfl⟩

end JsProof.Test262.CallActual
