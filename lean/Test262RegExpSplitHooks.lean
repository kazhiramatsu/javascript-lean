import Test262RegExpSplitMachine
import Test262RegExpSplitBorrow
import ObjectRegExpSplitFailures

/-! The setter and getter are callable only with the installed identity
and receiver. Getters on result records must be the registered poison
closures. The missing-call sentinel cannot discharge any observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open StringScripts (World State user raiseError)
open RegExpClosures (Reply)
open RegExpCallback (install dispatch)

def unsupported (h : World) : Reply := (.throwValue .undef,h)

theorem unsupported_rejected (want : RegExpParts.Expected) (h : World) :
    RegExpParts.inspect want (unsupported h) = none := by cases want <;> rfl

def Machine.write (b : Machine) (i : ObjectId) : Calls State := fun fn self args h =>
  if self = .object i ∧ b.writeId i = some fn then
    match b.set,args with
    | some x,[v] => (setter h v x).getD (unsupported h)
    | _,_ => unsupported h
  else unsupported h

def Machine.read (b : Machine) (i : ObjectId) : Calls State := fun fn self args h =>
  match args with
  | [] =>
    if self = .object i then
      if b.readId i = some fn then
        match b.get with
        | some act => (getter h act).getD (unsupported h)
        | none => unsupported h
      else unsupported h
    else
      match user h fn with
      | some ⟨none,.raise⟩ => raiseError h
      | _ => unsupported h
  | _ => unsupported h

theorem written {b : Machine} (has : b.set = some x) (key : b.writeId i = some fn)
    (ok : b.write i fn (.object i) [v] h = out) (valid : out ≠ unsupported h) :
    DidSet h v x out := by
  simp only [Machine.write,key,true_and,ite_true,has] at ok
  cases hit : setter h v x with
  | none => rw [hit] at ok;exact False.elim (valid ok.symm)
  | some r => rw [hit] at ok;cases ok;exact did_set hit

theorem cursor_read {b : Machine} (has : b.get = some x) (key : b.readId i = some fn)
    (ok : b.read i fn (.object i) [] h = out) (valid : out ≠ unsupported h) :
    getter h x = some out := by
  rw [Machine.read] at ok
  rw [ite_eq_left rfl,ite_eq_left key,has] at ok
  change (getter h x).getD (unsupported h) = out at ok
  cases hit : getter h x with
  | none => rw [hit] at ok;exact False.elim (valid ok.symm)
  | some r => rw [hit] at ok;cases ok;rfl

theorem poison_read (distinct : self ≠ Objects.Value.object i) (found : user h fn = some throwing)
    (b : Machine) : b.read i fn self [] h = raiseError h := by
  rw [Machine.read]
  rw [ite_eq_right distinct,found] <;> rfl

def base := RegExpMatches.ops none []

def Machine.ops (b : Machine) (i : ObjectId) : RegExpExec.Ops State :=
  let lib := install base (b.exec i) (callback b.body)
  {lib.exec with getter := b.read i, setter := b.write i}

theorem exec_called (b : Machine) (h : World) (i : ObjectId) (s : Values.Text) :
    (b.ops i).strings.conversion.callable h (.object (b.exec i)) = true ∧
    RegExpExec.call (b.ops i) i s (.object (b.exec i)) h =
      callback b.body h (.object i) [.primitive (.text s)] :=
  dispatch base (b.exec i) (callback b.body) h _ _

theorem exec_effect {b : Machine}
    (hit : RegExpExec.call (b.ops i) i s (.object (b.exec i)) h = some out) :
    Executed ⟨.object i,[.primitive (.text s)]⟩ b.body.result h b.body.commands out := by
  rw [(exec_called b h i s).2] at hit
  exact called hit

theorem method_effect {b : Machine} (ne : fn ≠ b.exec i) (found : user h fn = some f) :
    (b.ops i).strings.conversion.call h (.object fn) (.object self) args =
      StringScripts.invoke f h :=
  RegExpCallback.method_call base (b.exec i) (callback b.body) ne found self args

end JsProof.Test262.RegExpSplitDynamic
