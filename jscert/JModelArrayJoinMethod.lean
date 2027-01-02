import JModelArrayJoinNested

/-! Specialize the recursive schedule at the source reader's depth
and printer. Both the full stringifier and direct join use this schedule. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (algorithm asValue Builtin)
open Flow.JoinSchedule (prepare prepare_iff element element_iff)

abbrev converter := recurse NumberText.render 8

theorem converter_ok : Models converter (JoinScripts.convert NumberText.render) :=
  recurses NumberText.render 8

def builtin (self : V) (args : List V) : Method → ResultCode V
  | .join => join converter self (args.head?.getD .undef)
  | .stringify => Flow.JoinDispatch.stringify (ArrayJoinVM.dispatcher converter) JoinScripts.dispatcher self

theorem builtin_effect (self args m h) :
    effect (builtin self args m) h = JoinScripts.invoke NumberText.render h self args m := by
  cases m with
  | join => exact join_effect converter_ok self (args.head?.getD .undef) h
  | stringify => exact effect_of_implements (Flow.JoinDispatch.stringify_iff (routes converter_ok) self) h

theorem builtin_iff {self args m out} :
    Runs machine (builtin self args m) h out t ↔ Builtin h self args (out,t) m := by
  rw [Flow.Linear.runs_iff,builtin_effect,JoinScripts.builtin_iff]

/-- Expose the heap between a getter and element conversion as well as
the heap that the next getter will see. -/
inductive Pieces (i : ObjectId) : Realm → Nat → List Text → Realm → Prop
  | done {s k} : Pieces i s k [] s
  | more {s k v a b w z rest} :
      Runs machine ((schedule converter).base.get i (Assign.indexKey k)) s (.normal v) a →
      Runs machine (element (schedule converter) v) a (.normal w) b →
      Pieces i b (k+1) rest z → Pieces i s k (w::rest) z

theorem pieces_iff {k ws} : Pieces i h k ws t ↔ ArrayJoin.Picks algorithm i h k ws t := by
  have ok := scheduled converter_ok
  constructor
  · intro seen
    induction seen with
    | done => exact .done
    | more get render _ rest =>
      exact .more ((ok.base.get _ _).mp get) ((element_iff ok _).mp render) rest
  · intro seen
    induction seen with
    | done => exact .done
    | more get render _ rest =>
      exact .more ((ok.base.get _ _).mpr get) ((element_iff ok _).mpr render) rest

theorem joined {self args x} (ok : Runs machine (builtin self args .join) h (.normal x) t) :
    ∃ p start units s,
      Runs machine (prepare (schedule converter) self (args.head?.getD .undef)) h (.normal p) start ∧
      Pieces p.source start 0 units t ∧ units.length = p.length ∧ p.length ≤ JoinScripts.budget ∧
      s = ArrayJoin.render p.separator 0 [] units ∧ s.Representable ∧ x = asValue s := by
  obtain ⟨p,start,units,s,prep,parts,eq,bound,rendered,valid,rfl⟩ :=
    (builtin_iff.mp ok).joined
  exact ⟨p,start,units,s,(prepare_iff (scheduled converter_ok) ..).mpr prep,
    pieces_iff.mpr parts,eq,bound,rendered,valid,rfl⟩

end JsProof.JSCert.Registered.ArrayJoinVM
