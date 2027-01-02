import JModelModuleCycleFault

/-!
The first assertion group uses a prototype walk and an ordinary read
of message. The later assertion compares object identity, so matching
the first error's text never suffices to justify the second catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleChecks
open Test262 Test262.DynamicCycle
open DynamicActive.Intrinsic (key noGetter)
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {h : DynamicErrored.Heap} {i : Nat} {msg expected : Text} {x y : Async.Value}

def Instance (h : DynamicErrored.Heap) (i : Nat) :=
  ∃ obj t proto,
    Runs machine (IntrinsicHeap.load 9 "prototype") (h,{}) proto (t,{}) ∧
    t.node i = some obj ∧ Objects.Prototypes.walk t proto obj.prototype 4 = some true

theorem instance_iff : Instance h i ↔ isError h i = some true := by
  unfold isError DynamicActive.Intrinsic.read
  constructor
  · rintro ⟨obj,t,proto,read,lookup,walk⟩
    refine bind_some_iff.mpr ⟨_,Objects.get_iff.mp (IntrinsicHeap.load_iff.mp read).1,?_⟩
    exact bind_some_iff.mpr ⟨_,lookup,walk⟩
  · intro ok
    obtain ⟨⟨r,t⟩,read,ok⟩ := bind_some_iff.mp ok
    cases r with
    | normal value =>
      cases value with
      | object proto =>
        obtain ⟨obj,lookup,walk⟩ := bind_some_iff.mp ok
        exact ⟨obj,t,proto,IntrinsicHeap.load_iff.mpr ⟨Objects.get_iff.mpr read,rfl⟩,lookup,walk⟩
      | _ => cases ok
    | _ => cases ok

theorem linked (ok : Instance h i) :
    ∃ obj t proto, t.node i = some obj ∧
      Runs machine (IntrinsicHeap.load 9 "prototype") (h,{}) proto (t,{}) ∧
      Objects.Prototypes.leads t obj.prototype proto := by
  obtain ⟨obj,t,proto,read,found,walk⟩ := ok
  exact ⟨obj,t,proto,found,read,(Objects.Prototypes.walk_iff walk).mp rfl⟩

def Message (h : DynamicErrored.Heap) (i : Nat) (msg : Text) :=
  ∃ t, Objects.Get noGetter h i (key "message") (.object i) 4
    (.normal (.primitive (.text msg)),t)

theorem message_iff : Message h i msg ↔ errorText h i = some msg := by
  unfold errorText DynamicActive.Intrinsic.read
  constructor
  · rintro ⟨_,read⟩; exact bind_some_iff.mpr ⟨_,Objects.get_iff.mp read,rfl⟩
  · intro ok
    obtain ⟨⟨r,t⟩,read,ok⟩ := bind_some_iff.mp ok
    cases r with
    | normal val =>
      cases val with
      | primitive d =>
        cases d with
        | text value => cases ok; exact ⟨t,Objects.get_iff.mpr read⟩
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok

def Inspected (h : DynamicErrored.Heap) (x : Async.Value) (expected : Text) :=
  ∃ id, x = .object id ∧ Instance h id ∧ Message h id expected

theorem inspected_iff : Inspected h x expected ↔ initialChecks h x expected = some true := by
  cases x with
  | scalar d =>
    constructor
    · rintro ⟨i,eq,_⟩; cases eq
    · unfold initialChecks
      cases (Async.Value.scalar d).same (.scalar .null) <;> intro bad <;> cases bad
  | testError _ | promise _ =>
    constructor
    · rintro ⟨i,eq,_⟩; cases eq
    · intro bad; cases bad
  | object id =>
    have reduce : Inspected h (.object id) expected ↔
        Instance h id ∧ Message h id expected := by
      constructor
      · rintro ⟨_,eq,ok⟩; cases eq; exact ok
      · exact fun h => ⟨id,rfl,h⟩
    rw [reduce,instance_iff,message_iff,initialChecks]
    cases isError h id with
    | none => exact ⟨fun h => (nomatch h.1),fun h => nomatch h⟩
    | some b =>
      cases b with
      | false => exact ⟨fun h => (nomatch h.1),fun h => nomatch h⟩
      | true =>
        change _ ↔ (errorText h id >>= fun t => some (Harness.same (.text t) (.text expected))) = _
        cases errorText h id with
        | none => exact ⟨fun h => (nomatch h.2),fun h => nomatch h⟩
        | some t =>
          rw [Option.bind_eq_bind,Option.bind_some,Option.some.injEq,Option.some.injEq,
            Option.some.injEq,Harness.same_iff,Values.Datum.text.injEq]
          exact ⟨And.right,fun eq => ⟨rfl,eq⟩⟩

theorem identity (a : Inspected h x expected) : finalChecks x y = true ↔ y = x := by
  obtain ⟨i,rfl,_⟩ := a
  exact identity_iff

end JsProof.JSCert.Registered.CycleChecks
