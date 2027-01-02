import FlowKeyedRequestCommands

/-!
For each callback script retain its strict-mode requirement and the
complete final store. No sloppy-mode claim can follow from a receiver
probe that specifically requires strict execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRequestComposition
open Values Objects Flow.Linear KeyedRequest
open GeneratorMeta (V key flag num)
open KeyedTable (Reply Leaf Base)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {i : ObjectId} {v self : V} {r : Reply}
  {b : Body} {cmd : Cmd} {e : KeyedRequest.Expr} {args : List V}
  {xs ys : List Cmd} {p : KeyedRequest.Program} {mode : Use} {strict : Bool}


def scriptPlan (xs : List Cmd) := KeyedSchedule.schedule command xs

theorem append :
    Trace (scriptPlan (xs ++ ys)) s () t ↔
    ∃ u, Trace (scriptPlan xs) s () u ∧ Trace (scriptPlan ys) u () t :=
  KeyedSchedule.append

theorem failed (no : ∀ u, ¬ Trace (scriptPlan xs) s () u) :
    ¬ Trace (scriptPlan (xs ++ ys)) s () t := KeyedSchedule.prefix_failed no

theorem run_eq : store (scriptPlan xs) s = execute s xs :=
  KeyedSchedule.execute_eq run execute (fun _ => rfl) (fun _ _ _ => rfl)
    (fun w c => command_eq c w)

theorem script_iff : Trace (scriptPlan xs) s () t ↔ Steps s xs t := by
  rw [Trace,store_trace,run_eq,steps_iff]

def File (mode : Use) (p : KeyedRequest.Program) (t : KeyedRequest.State) :=
  modeFor p = mode ∧ Trace (scriptPlan p.body) {} () t

theorem file_iff : File mode p t ↔ Passed mode p t :=
  and_congr_right fun _ => script_iff

theorem check_iff : p.accept mode = true ↔ ∃ t, File mode p t :=
  KeyedRequest.check_iff.trans (exists_congr fun _ => file_iff.symm)

theorem unique {other : Use} (a : File mode p s) (b : File other p t) :
    mode = other ∧ s = t := ⟨a.1.symm.trans b.1,KeyedSchedule.unique a.2 b.2⟩

def Pass (mode : Use) (strict : Bool) (effective : String) : Prop :=
  (mode = .strictOnly → strict = true) ∧
    ∃ ts p, LexedWith KeyedRequest.lexAll strict effective ts ∧
      KeyedRequest.parse ts = some p ∧ ∃ z, File mode p z

theorem pass_iff {src : String} :
    Pass mode strict src ↔ KeyedRequest.Pass mode strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedRequest.Tokens} {use : Use}
    (ordinary : use ≠ .strictOnly) (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedRequest.lexAll body = .ok ts) (read : KeyedRequest.parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨fun no => False.elim (ordinary no),ts,p,lexedWith KeyedRequest.lexAll bind comment lex mode,
    read,check_iff.mp checked⟩

theorem passStrict {src header body : String} {ts : KeyedRequest.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedRequest.lexAll body = .ok ts) (read : KeyedRequest.parse ts = some p)
    (checked : p.strictOnly = true) : Pass .strictOnly true (script true src) :=
  ⟨fun _ => rfl,ts,p,lexedWith KeyedRequest.lexAll bind comment lex true,read,
    check_iff.mp checked⟩

end JsProof.Test262.KeyedRequestComposition
