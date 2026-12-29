import Test262StringPatternCall
import Test262RegExpMatchGate

/-! RegExpCreate with omitted flags and a defined pattern. Allocate
the fresh object *before* the potentially effectful ToString. Its
own lastIndex starts as undefined. Record the compiled pattern and
check the ordinary write of +0 only after a successful conversion.
A failed conversion returns its abrupt completion and current heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.StringPatternBuild
open Objects
open Values (Text)
open StringScripts (World State getter)
open RegExpProtocol (Instance)

def shell := StringScripts.proto StringFlags.prototype
  [(RegExpExec.lastKey,.data .undef true false false)]

def zero := Objects.Value.primitive (.number .posZero)

def attach (i : ObjectId) (pat : RegExpSyntax.Literal) : Instance :=
  ⟨⟨i,pat.code⟩,pat.flags⟩

def complete (i : ObjectId) (h : World) (s : Text) : Option (Instance × World) := do
  let pat ← StringPattern.compile s
  let t ← RegExpMatchReject.put h i RegExpExec.lastKey zero
  return (attach i pat,t)

def Completed (i : ObjectId) (h : World) (s : Text) (r : Instance) (t : World) :=
  ∃ pat, StringPattern.Compiled s pat ∧ r = attach i pat ∧
    Objects.Set getter h i RegExpExec.lastKey zero (.object i) 3 (.normal true,t)

theorem completed (ok : complete i h s = some (r,t)) : Completed i h s r t := by
  obtain ⟨pat,compiled,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,updated,done⟩ := Assign.bind_some_iff.mp rest
  cases done;exact ⟨_,StringPattern.compiled compiled,rfl,RegExpMatchReject.written updated⟩

def make (ops : Strings.Ops State) (h : World) (v : Objects.Value) :
    Option (Outcome State Instance) := do
  guard (decide (v ≠ .undef))
  let (i,t) := h.allocate shell
  let arg ← Strings.toText ops t v
  arg.bind fun s u => do
    let (r,w) ← complete i u s
    return (.normal r,w)

inductive Finish (i : ObjectId) : Outcome State Text → Outcome State Instance → Prop where
  | thrown : Finish i (.throwValue e,t) (.throwValue e,t)
  | failed : Finish i (.typeError,t) (.typeError,t)
  | normal : Completed i h s r t → Finish i (.normal s,h) (.normal r,t)

def Made (ops : Strings.Ops State) (h : World) (v : Objects.Value) (out : Outcome State Instance) :=
  ∃ i t result, v ≠ .undef ∧ h.allocate shell = (i,t) ∧ h.node i = none ∧
    t.node i = some shell ∧ Strings.Coerced ops t v .string ops.codec.asText result ∧
    Finish i result out

theorem made (ok : make ops h v = some out) : Made ops h v out := by
  obtain ⟨_,defined,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,converted,done⟩ := Assign.bind_some_iff.mp rest
  refine ⟨_,_,_,of_decide_eq_true (GeneratorMeta.guarded defined),rfl,
    h.allocate_fresh shell,h.node_allocate shell,Strings.coerce_iff.mp converted,?_⟩
  cases c with
  | typeError => cases done;exact .failed
  | throwValue => cases done;exact .thrown
  | normal =>
    obtain ⟨⟨_,_⟩,finished,f⟩ := Assign.bind_some_iff.mp done
    cases f
    exact .normal (completed finished)

theorem abrupt (failure : Strings.toText ops (h.allocate shell).2 v = some (.throwValue e,t))
    (defined : v ≠ .undef) : make ops h v = some (.throwValue e,t) := by
  unfold make
  rw [show decide (v ≠ .undef) = true from decide_eq_true defined]
  dsimp only [guard,Bind.bind,Option.bind,ite_true,Pure.pure]
  rw [failure];rfl

end JsProof.Test262.StringPatternBuild
