import JModelRealmHistory
import JModelBoundProgram

/-!
Tie each construction to the parsed source. Count the events, order
their identities and pass every resulting binding to subsequent code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RealmConstructor
open Test262 Test262.ProtoRealm
open GeneratorMeta (V key)
open Flow (Runs)
open Flow.Linear (Code effect machine fetch require require_iff)
variable {s t u : ProtoRealm.World} {actor : Actor} {p : ProtoRealm.Plan}
  {x : String} {c : ProtoRealm.Command} {cs xs ys : List ProtoRealm.Command}
  {es fs gs : List ProtoRealm.Event}

variable {strict : Bool} {src input : String} {ts : ProtoRealm.Tokens} {a : ProtoRealm.Program}

def compile (a : ProtoRealm.Program) := program a.commands

def Report (a : ProtoRealm.Program) (es : List ProtoRealm.Event) (t : ProtoRealm.World) :=
  (a.commands.filter ProtoRealm.Command.creates).length = 1 ∧
  a.commands.any ProtoRealm.Command.compares = true ∧
  es.length = (a.commands.filter ProtoRealm.Command.compares).length ∧
  ProtoRealm.Sequence 1 es t.next

def Source := ReadProgram.File ProtoRealm.lexAll ProtoRealm.parse compile {} Report

theorem file : ProtoRealm.Pass strict src ↔ Source strict src := by
  rw [Source,ReadProgram.file_iff]
  constructor
  · rintro ⟨tokens,q,lex,read,count,any,evs,w,ran,len⟩
    exact ⟨tokens,q,lex,read,evs,w,Flow.VM.execution_iff.mpr (ran_iff.mpr ran),
      count,any,len,ran.sequence⟩
  · rintro ⟨tokens,q,lex,read,evs,w,path,count,any,len,_⟩
    exact ⟨tokens,q,lex,read,count,any,evs,w,ran_iff.mp (Flow.VM.execution_iff.mp path),len⟩

theorem resume {Q R A : Type} {exp : Flow.Expansion ProtoRealm.World Q R} {v : A}
    {next : ProtoRealm.Program → List ProtoRealm.Event → Flow.Plan ProtoRealm.World Q R A}
    (read : ProtoRealm.lexAll input = .ok ts) (parsed : ProtoRealm.parse ts = some a)
    (ran : Ran s a.commands (es,t)) :
    Flow.VM.Trace exp
        (Flow.VM.start (ReadProgram.resume ProtoRealm.lexAll ProtoRealm.parse compile input next) s)
        (Flow.VM.start (.done v) u) ↔
    Flow.VM.Trace exp (Flow.VM.start (next a es) t) (Flow.VM.start (.done v) u) :=
  ReadProgram.continue_iff read parsed (Flow.VM.execution_iff.mpr (ran_iff.mpr ran))

end JsProof.JSCert.Registered.RealmConstructor
