import JModelAsyncMaskAccess

/-!
The first read precedes the declaration in the nested case. Both
stores target the lexical binding. After returning from the second
function, the caller's reads use the restored outer environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Masked
open Test262 Flow.Linear
open AsyncWithMask (Store heap scope chainFor withLocal observations)
open GeneratorMeta (V)

def bump (inside : Bool) : Code Store Unit :=
  (WithEvalComposition.resolve (scope "count") (chainFor inside 1)).bind fun
  | .normal (some (.frame 1)) => .read fun t =>
      .write {t with extra := {t.extra with count := t.extra.count+1}} (.done ())
  | _ => .blocked "missing lexical counter"

theorem increment (inside : Bool) (g : V) (v : Option V) (n : Nat) :
    effect (bump inside) (heap true g v n) = some ((),heap true g v (n+1)) := by
  rw [bump,sequence,WithEvalComposition.resolve_eq]
  cases inside <;> rfl

def localV (v : Option V) : Code Store Unit :=
  .read fun t => .write (withLocal t v) (.done ())

def begin (nested : Bool) : Code Store V :=
  (localV (if nested then none else some .undef)).bind fun _ =>
  (bump false).bind fun _ => (bump true).bind fun _ =>
  (read true).bind fun result =>
    (if nested then localV (some .undef) else .done ()).bind fun _ =>
      .done result.2

theorem begun (nested : Bool) (g : V) (n : Nat) :
    effect (begin nested) (heap true g none n) =
      some ((if nested then g else .undef),heap true g (some .undef) (n+2)) := by
  cases nested <;> rfl

def inner (x y : V) : Code Store (List V) :=
  (bump false).bind fun _ => (write false x).bind fun _ =>
  (bump true).bind fun _ => (read true).bind fun mid =>
  (write true y).bind fun _ => (read false).bind fun after =>
  direct.bind fun g => .done [mid.2,after.2,g]

theorem inner_eq (g x y : V) (n : Nat) :
    effect (inner x y) (heap true g (some .undef) n) =
      some ([x,y,g],heap true g (some y) (n+2)) := by
  rw [inner,sequence,increment]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,write_eq]
  rfl

def outer (nested : Bool) : Code Store (List V) :=
  (localV none).bind fun _ =>
  if nested then
    (read false).bind fun rest => direct.bind fun g => .done [rest.2,g]
  else .done []

theorem outer_eq (nested : Bool) (g y : V) (n : Nat) :
    effect (outer nested) (heap true g (some y) n) =
      some ((if nested then [g,g] else []),heap true g none n) := by
  cases nested <;> rfl

def body (nested : Bool) (x y : V) : Code Store (List V) :=
  (bump false).bind fun _ => (begin nested).bind fun first =>
  (inner x y).bind fun seen => (outer nested).bind fun more =>
    .done (first :: (seen ++ more))

theorem body_eq (nested : Bool) (g x y : V) (n : Nat) :
    effect (body nested x y) (heap true g none n) =
      some (observations nested g x y,heap true g none (n+5)) := by
  rw [body,sequence,increment]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,begun]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,inner_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,outer_eq]
  cases nested <;> rfl

end JsProof.JSCert.Registered.Masked
