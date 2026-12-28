import Test262AccessorCaptureEffect

/-!
Relate complete source input to ordered updates of the two distinct outer bindings and ordinary getter/setter calls. Each temporary array dies after its own conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCapture
open Values (Text Datum Number)
open Objects
open Classes.DecimalKeys (splitBind)
open Classes.WithComputed (Prim Expression Item Assertion Assignment State)

open Classes.WithComputed (Stage observe)

def begin : Option Stage := Classes.WithComputed.start (.cell "stringSet") (.object "obj")

def run (p : Program) : Option (Datum × Classes.WithComputed.State) := do
  let objects ← begin
  let first ← add ⟨.undef,objects⟩ p.getter (some p.value)
  let second ← add first p.setter none
  let heap ← second.objects.finish (.object "obj")
  let final ← use p ⟨second.objects.global,heap⟩
  pure (second.underscore,final)

def check (p : Program) := (run p).isSome

def Effects (p : Program) : Prop :=
  ∃ objects first second heap final,
    begin = some objects ∧
    Added ⟨.undef,objects⟩ p.getter (some p.value) first ∧
    Added first p.setter none second ∧
    first.underscore = .text p.getter.value ∧ second.underscore = .text p.setter.value ∧
    second.objects.finish (.object "obj") = some heap ∧
    Observed p ⟨second.objects.global,heap⟩ final ∧
    run p = some (.text p.setter.value,final)

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases out : run p with
    | none => rw [check,out] at ok; cases ok
    | some result =>
      have runOk := out
      obtain ⟨objects,start,ok⟩ := splitBind runOk
      obtain ⟨first,getter,ok⟩ := splitBind ok
      obtain ⟨second,setter,ok⟩ := splitBind ok
      obtain ⟨heap,finish,ok⟩ := splitBind ok
      obtain ⟨final,seen,ok⟩ := splitBind ok
      cases ok
      refine ⟨objects,first,second,heap,final,start,added getter,added setter,
        (added getter).1,(added setter).1,finish,observed seen,?_⟩
      rw [out,(added setter).1]
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,ok⟩
    rw [check,ok]
    rfl

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

end JsProof.Test262.AccessorCapture
