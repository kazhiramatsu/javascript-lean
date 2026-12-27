import ObjectStringAbrupt
import Test262StringCoercionScope
import Test262StringCaseCheckGuard

/-! The declaration in the try block is instantiated before execution.
The procedure computes the exception independently of the catch guard.
Every conversion uses the heap left by its predecessor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringAbrupt
open Objects
open Values (Text)
open StringCalls (Method Target remember)
open StringScripts (World State)
open StringCoercion (Frame Call)
open StringSplitOrder (ops)

def site (m : Method) : StringMethodLoan.Site := ⟨m.key,m.id⟩

structure Program where
  declarations : List StringCoercion.Decl
  target : Option Target
  method : Method
  call : Call
  result : String
  binder : String
  expected : Text
  deriving Lean.ToExpr

def Program.start (p : Program) : Frame :=
  ⟨remember p.result .undef StringCalls.initial,[]⟩

def prepare (p : Program) : Option Frame := do
  let f ← StringCoercion.setup p.start p.declarations
  let t ← StringCoercion.install (site p.method) f.heap p.target
  return ⟨t,f.methods⟩

def Prepared (p : Program) (next : Frame) :=
  ∃ f, StringCoercion.Prepared p.start p.declarations f ∧
    StringCoercion.Installed (site p.method) f.heap p.target next.heap ∧
    next.methods = f.methods

theorem prepared (ok : prepare p = some t) : Prepared p t := by
  obtain ⟨f,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,last,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨f,StringCoercion.prepared first,StringCoercion.installed last,rfl⟩

def execute (method : Method) (call : Call) (f : Frame) : Option (Strings.Trace State) := do
  let (r,vs,h) ← StringCoercion.resolve (site method) f.heap call
  (method.plan r vs).run (ops f.methods) h

def Thrown (method : Method) (call : Call) (f : Frame)
    (v : Objects.Value) (z : World) (events : List Strings.Event) :=
  ∃ r vs h, StringCoercion.Ready (site method) f.heap call r vs h ∧
    Strings.Threw (ops f.methods) v h (method.plan r vs) events z ∧
    Strings.Threw (ops f.methods) v h (method.plan r vs).ignoreAnswer events z ∧
    Strings.Effects (ops f.methods) h events (.throwValue v) z

theorem thrown (ok : execute m c f = some ⟨.throwValue v,z,events⟩) :
    Thrown m c f v z events := by
  obtain ⟨⟨r,vs,h⟩,args,ran⟩ := Assign.bind_some_iff.mp ok
  have step := Strings.threw_iff.mpr ran
  exact ⟨r,vs,h,StringCoercion.ready args,step,step.ignore,Strings.effects step.executed⟩

def run (p : Program) : Option World := do
  let f ← prepare p
  let ⟨.throwValue (.primitive (.text msg)),z,_⟩ ← execute p.method p.call f | none
  if msg = p.expected ∧ z.extra.read p.result = some .undef ∧ z.extra.read p.binder = none then
    return z
  else none

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  let m := p.method
  Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈ Properties.standard "String" ∧
  ∃ f msg z events, Prepared p f ∧ Thrown m p.call f (.primitive (.text msg)) z events ∧
    z.extra.read p.result = some .undef ∧
    ((StringCast.Frame.mk z []).write p.binder (.primitive (.text msg))).heap.extra.read
      p.binder = some (.primitive (.text msg)) ∧
    Harness.strict (.text msg) (.text p.expected) = true ∧ z.extra.read p.binder = none

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases hit : run p with
  | none => rw [check,hit] at ok;cases ok
  | some last =>
    obtain ⟨f,setup,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨out,call,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next msg z events =>
      split at done
      next yes =>
        exact ⟨StringCalls.specified _,f,msg,z,events,prepared setup,thrown call,
          yes.2.1,StringCast.read_back _ _ _,by rw [yes.1];exact decide_eq_true rfl,yes.2.2⟩
      next => cases done
    next => cases done

end JsProof.Test262.StringAbrupt
