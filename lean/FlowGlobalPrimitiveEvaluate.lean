import FlowGlobalPrimitiveWrites

/-!
Re-read Infinity for every operand, including the comparison
against Number.POSITIVE_INFINITY. For the accepted direct eval,
only sloppy code declares a configurable global property. The
private strict binding disappears before the caller post-check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalPrimitiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (define define_eq expect expected Hook)
open GlobalPrimitive (Variable Mode Field V Effect Fixed Assign Committed num kind
  root root_fixed declare declared_fixed setVar stored)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict : Bool} {call : Hook} {h t u : Store} {x : Reserved}
  {i : ObjectId} {proto : Option ObjectId} {v : V} {m : Mode}

open GlobalPrimitive (numeric evalHeap)

def infinity (call : Hook) (tag : Text) (finite nan : Bool) : Code Store Unit :=
  (typeOf call .infinity).bind fun seen =>
    require (seen = tag) <|
    (read call 0 GlobalPrimitive.Name.infinity.key 1).bind fun
    | .primitive a =>
      require (NumberOps.isFinite a = finite) <|
      (read call 0 GlobalPrimitive.Name.infinity.key 1).bind fun
      | .primitive b =>
        require (NumberOps.isNaN b = nan) <|
        (read call 0 GlobalPrimitive.Name.infinity.key 1).bind fun lhs =>
          (read call 0 (varKey "Number") 1).bind fun
          | .object i => (read call i (varKey "POSITIVE_INFINITY") 1).bind fun rhs =>
            require (lhs = rhs) (.done ())
          | _ => .blocked "missing Number"
      | _ => .blocked "expected numeric predicate argument"
    | _ => .blocked "expected numeric predicate argument"

theorem infinity_iff {tag finite nan} :
    Trace (infinity call tag finite nan) numeric () t ↔
      (GlobalPrimitive.Program.infinity tag finite nan).Agrees ∧ t = numeric := by
  obtain ⟨fixed,ctor,pos,_⟩ := GlobalPrimitive.positive_infinity call
  rw [Trace,store_trace,infinity,store_continue (typeOf_eq fixed call),guard_ok,
    store_continue (load fixed call)]
  dsimp only
  rw [guard_ok,store_continue (load fixed call)]
  dsimp only
  rw [guard_ok,store_continue (load fixed call),store_continue (trace_iff.mp (read_iff.mpr ctor))]
  dsimp only
  rw [store_continue (trace_iff.mp (read_iff.mpr pos)),finish_ok,and_iff_right rfl]
  simp only [GlobalPrimitive.Program.Agrees,and_assoc]

def localVar : Code Objects.TopLevel.Versions Unit :=
  .write [(Variable.evalVar.key,.mk (some .undef) true)] <|
    .read fun cells => fetch (Objects.TopLevel.find Variable.evalVar.key cells) fun cell =>
      require (cell = ⟨some .undef,true⟩) (.done ())

def direct (strict : Bool) : Code Store V :=
  if strict then (isolate [] localVar).bind fun _ => .done .undef
  else (create .evalVar true).bind fun _ => .done .undef

theorem direct_eq (strict : Bool) :
    effect (direct strict) (root .undef) = some (.undef,evalHeap strict) := by
  cases strict with
  | true => rfl
  | false =>
    rw [direct,ite_eq_right (by decide),resume,created];rfl

def evaluated (call : Hook) (strict : Bool) (tag src : Text) : Code Store Unit :=
  (typeOf call .undef).bind fun seen =>
    require (seen = tag) <|
    (read call 0 GlobalPrimitive.Name.undef.key 1).bind fun first =>
      require (first = .undef) <|
      (read call 0 GlobalPrimitive.Name.undef.key 1).bind fun lhs =>
        require (src = ascii "var x") <|
        (direct strict).bind fun rhs =>
          require (lhs = rhs) (expect call GlobalPrimitive.Name.undef.key .undef)

theorem evaluated_iff {tag src} :
    Trace (evaluated call strict tag src) (root .undef) () t ↔
      kind .undef = tag ∧ src = ascii "var x" ∧ t = evalHeap strict := by
  have fixed := root_fixed .undef
  have get := (GlobalPrimitive.direct_var strict call).2.1
  rw [Trace,store_trace,evaluated,store_continue (typeOf_eq fixed call),guard_ok,
    store_continue (load fixed call),guard_ok,and_iff_right (by rfl : Objects.Value.primitive
      GlobalPrimitive.Name.undef.value = .undef),store_continue (load fixed call),guard_ok,
    store_continue (direct_eq strict),guard_ok,and_iff_right (by rfl : Objects.Value.primitive
      GlobalPrimitive.Name.undef.value = .undef),expected get,Option.some.injEq,eq_comm (a:=evalHeap strict)]
  rfl

end JsProof.Test262.GlobalPrimitiveComposition
