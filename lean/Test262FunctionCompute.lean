import Test262FunctionComputeParse

/-!
Full source certificates for expression calls, recursive functions, nested assignments, callbacks and paired field reads. Recursive inputs additionally expose exact integer values and the least sufficient stack depth.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Number Text)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open Compound.ArithmeticNumber (sum product)

open JsProof.Test262.Runtime (Tokens)
open Recursive (allocated target expected exactAt factorial)

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ok⟩

theorem Pass.result {strict src} (ok : Pass strict src) :
    ∃ ts p xs, LexedWith lex strict src ts ∧ grammar ts = some (p,[]) ∧
      execute strict p = some xs ∧ Agrees xs p.required := by
  obtain ⟨ts,p,tokens,parsed,xs,run,agree⟩ := ok
  exact ⟨ts,p,xs,tokens,parse_iff.mp parsed,run,agree⟩

theorem Observed.recursive {strict form d n}
    (ok : Observed strict (.factorial form d n)) :
    let x := target form d
    let r := expected form d
    let c := (Recursive.prepare strict form).closure
    Recursive.Returns c x r ∧
      NumberOps.Exact (.number x) ((form.stopping+d : Nat) : Int) ∧
      NumberOps.Exact (.number r.value) ((factorial (form.stopping+d) : Nat) : Int) ∧
      (∀ k, Recursive.call c k x = some r ↔ d < k) ∧
      (∀ k, k ≤ d → Recursive.call c k x = none) ∧
      Agrees (Recursive.readings form (num (factorial (form.stopping+d))))
        (Recursive.readings form (num n)) := by
  obtain ⟨xs,run,agree⟩ := ok
  obtain ⟨verified,trace,rfl⟩ := Recursive.trace (strict := strict) (form := form) (depth := d) run
  obtain ⟨input,output⟩ := Recursive.exact_values form verified
  refine ⟨trace,input,output,?_,fun k le => Recursive.too_small trace (Nat.lt_succ_of_le le),agree⟩
  intro k
  rw [Recursive.call_iff]
  exact ⟨fun h => h.2,fun big => ⟨trace,big⟩⟩


theorem Agrees.head {x y xs ys} (ok : Agrees (x::xs) (y::ys)) :
    ObjectBox.strict x y = true ∧ Agrees xs ys := by
  cases ok with | value equal rest => exact ⟨equal,rest⟩

theorem comparison {form : Recursive.Form} {x y : Number}
    (ok : Agrees (Recursive.readings form (Recursive.point x))
      (Recursive.readings form (Recursive.point y))) :
    x.strictEqual y = true := by
  cases form with
  | inline => exact (ok.head.2.head).1
  | _ => exact ok.head.1

theorem same_number {x y : Number} {z : Int} (same : x.strictEqual y = true)
    (value : NumberOps.Exact (.number x) z) : NumberOps.Exact (.number y) z := by
  obtain ⟨_,_,rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (Number.strictEqual_iff x y).mp same
  · exact value
  · exact value
  · exact value

theorem Observed.expected_integer {strict form d n}
    (ok : Observed strict (.factorial form d n)) :
    NumberOps.Exact (.number (.ofNat n)) ((factorial (form.stopping+d) : Nat) : Int) := by
  obtain ⟨_,_,result,_,_,observed⟩ := ok.recursive
  exact same_number (comparison observed) result

end JsProof.Test262.FunctionCompute
