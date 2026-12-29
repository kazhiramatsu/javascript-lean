import Test262Reflexivity
import Test262ArrayLocaleElementsStrictRead
import ObjectArrayJoinDense
import ObjectArrayLocale

/-!
Read-only Boolean literals are served from the local array store.
Their primitive receiver is passed through GetV and Invoke in the
independent realm containing the patched Boolean prototype. Keep the
first call's heap as input to the second so closure creation is visible.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Strict
open GeneratorMeta (ascii)
open ObjectLocale (World State localeKey outer patch initial entered)

def ops : TypedArrays.Locale.Ops State where
  base := ArrayJoin.Dense.base (ArrayJoin.Dense.array flag [true,false]) 40
  invoke h v args := Invocation.invoke outer h v localeKey args
  text h v := do
    let .primitive (.text units) := v | none
    return (.normal units,h)

def start (p : Program) := (patch (initial true) p.update).getD (initial true)

def next (h : World) (b : Bool) :=
  ((Invocation.invoke outer h (flag b) localeKey []).getD (.typeError,h)).2

def first (p : Program) := next (start p) true
def last (p : Program) := next (first p) false

def fragment := ascii "boolean"

theorem patched (p : Program) : patch (initial true) p.update = some (start p) := by
  cases p <;> rfl

def expected (p : Program) (b : Bool) : List (V × V) :=
  let item := (flag b,str "boolean")
  match p with
  | .method => [item]
  | .getter _ => [item,item]

def events (p : Program) :=
  ((last p).extra.events.reverse.filterMap (entered (last p)),(last p).extra.invalid)

def predicted (p : Program) := (expected p true ++ expected p false,false)

private theorem method_events : events .method = predicted .method := by kernel_rfl
private theorem getter_events :
    (fun x => events (.getter x)) = (fun x => predicted (.getter x)) := by kernel_rfl

theorem entries (p : Program) : events p = predicted p := by
  cases p with
  | method => exact method_events
  | getter x => exact congrFun getter_events x

theorem first_read (p : Program) (args : List V) :
    ops.invoke (start p) (flag true) args = some (.normal (str "boolean"),first p) := by
  cases p <;> rfl

def read2 (p : Program) (args : List V) := ops.invoke (first p) (flag false) args
def expected2 (p : Program) (_args : List V) : Option ObjectLocale.Response :=
  some (.normal (str "boolean"),last p)

private theorem method2 : read2 .method = expected2 .method := by kernel_rfl
private theorem getter2 :
    (fun x => read2 (.getter x)) = (fun x => expected2 (.getter x)) := by kernel_rfl

theorem second_read (p : Program) (args : List V) :
    ops.invoke (first p) (flag false) args = some (.normal (str "boolean"),last p) := by
  cases p with
  | method => exact congrFun method2 args
  | getter x => exact congrFun (congrFun getter2 x) args

theorem rendered {h t : World} {b : Bool} {args : List V}
    (call : ops.invoke h (flag b) args = some (.normal (str "boolean"),t)) :
    ArrayJoin.element (ops.adapt args) h (flag b) = some (.normal fragment,t) := by
  change Outcome.after (ops.invoke h (flag b) args) (fun v h => ops.text h v) = _
  rw [call];rfl

theorem picks (p : Program) (args : List V) :
    ArrayJoin.Picks (ops.adapt args) 40 (start p) 0 [fragment,fragment] (last p) := by
  refine .more (v:=flag true) (t:=start p) (u:=first p) ?_ (rendered (first_read p args))
    (.more (v:=flag false) (t:=first p) (u:=last p) ?_ (rendered (second_read p args)) .done)
  · exact ArrayJoin.Dense.indexed flag (xs:=[true,false]) (by decide) rfl 40 _
  · exact ArrayJoin.Dense.indexed flag (xs:=[true,false]) (by decide) rfl 40 _

theorem measured (h : World) (args : List V) :
    ArrayJoin.measure (ops.adapt args) h 40 = some (.normal 2,h) := by
  have got : ops.base.get h 40 Assign.lengthKey =
      some (.normal (.primitive (.number (.ofNat 2))),h) := rfl
  rw [ArrayJoin.length_read (ops:=ops.adapt args) got]
  change some (Objects.Completion.normal (ArraySearch.toLength
    (ArraySearch.truncate (.ofNat 2))),h) = _
  rw [ArraySearch.length_nat (by decide)]

end Strict
end JsProof.Test262.ArrayLocaleElements
