import FlowClassStringProtocolGet

/-! The two versions of the protocol differ only in the initial
    eligibility test. Global matching methods inspect original flags
    before looking up the protocol method. All six use one interpreter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.StringProtocol
open Objects
open Objects.Strings.Protocol (Edition Input Ops)
open Values (Text)
open Linear (effect sequence machine emit effect_of_implements)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S : Type}
variable {m : Methods S} {ops : Ops S}

def inspect (m : Methods S) (ops : Ops S) (a : Input) (s : Text) : Request S :=
  if s.contains 103 then fetch m ops a else .done .typeError

theorem inspect_iff (ok : Models m ops) (a s) :
    Implements machine (inspect m ops a s) (Strings.Protocol.inspect ops a s) := by
  intro h out t
  rw [inspect,Strings.Protocol.inspect]
  cases s.contains 103
  · exact Implements.done _
  · exact fetch_iff ok a

def render (m : Methods S) (ops : Ops S) (a : Input) (v : Objects.Value) : Request S :=
  if Strings.nullish v then .done .typeError
  else next (PatternActions.text m.strings.conversion ops.strings v) (inspect m ops a)

theorem render_iff (ok : Models m ops) (a v) :
    Implements machine (render m ops a v) (Strings.Protocol.render ops a v) := by
  intro h out t
  rw [render,Strings.Protocol.render]
  cases Strings.nullish v
  · exact chain (PatternActions.text_iff (ops := ops.strings) ok.methods.convert v)
      (g := Strings.Protocol.inspect ops a) (inspect_iff ok a)
  · exact Implements.done _

def guardFlags (m : Methods S) (ops : Ops S) (a : Input) (i : ObjectId) (brand : Bool) : Request S :=
  if brand then
    next (m.strings.conversion.get i Strings.Protocol.flags) (render m ops a)
  else fetch m ops a

theorem guard_iff (ok : Models m ops) (a i b) :
    Implements machine (guardFlags m ops a i b) (Strings.Protocol.guardFlags ops a i b) := by
  intro h out t
  cases b
  · exact fetch_iff ok a
  · exact chain (ok.methods.convert.get i Strings.Protocol.flags)
      (g := Strings.Protocol.render ops a) (render_iff ok a)

def preflight (m : Methods S) (ops : Ops S) (a : Input) : Request S :=
  match a.pattern with
  | .object i =>
    if a.method.global then next (m.strings.regexp (.object i)) (guardFlags m ops a i)
    else fetch m ops a
  | _ => fetch m ops a

theorem preflight_iff (ok : Models m ops) (a) :
    Implements machine (preflight m ops a) (Strings.Protocol.preflight ops a) := by
  intro h out t
  rw [preflight,Strings.Protocol.preflight]
  cases a.pattern with
  | object i =>
    cases a.method.global
    · exact fetch_iff ok a
    · exact chain (ok.methods.probe (.object i))
        (g := Strings.Protocol.guardFlags ops a i) (guard_iff ok a i)
  | _ => exact fetch_iff ok a

def run (version : Edition) (m : Methods S) (ops : Ops S) (a : Input) : Request S :=
  if Strings.nullish a.receiver then .done .typeError
  else if Strings.Protocol.eligible version a.pattern then preflight m ops a
  else .done (.normal none)

theorem run_iff (ok : Models m ops) (version a) :
    Implements machine (run version m ops a) (Strings.Protocol.run version ops a) := by
  intro h out t
  rw [run,Strings.Protocol.run]
  cases Strings.nullish a.receiver
  · cases Strings.Protocol.eligible version a.pattern
    · exact Implements.done _
    · exact preflight_iff ok a
  exact Implements.done _

theorem executed (ok : Models m ops) {version a h out t} :
    Runs machine (run version m ops a) h out t ↔
      Strings.Protocol.Executed version ops a h (out,t) :=
  (run_iff ok version a).trans Strings.Protocol.run_iff

end JsProof.Flow.StringProtocol
