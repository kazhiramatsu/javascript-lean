import FlowObjectLocalePhase
import FlowSeries

/-! Reserve bindings over the entire script before the first
command executes. Each pass can be split at any command without
discarding the boundary heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocaleComposition
open ObjectLocale
open Objects (ObjectId Object Key)
open GeneratorMeta (V key str flag)
open Flow.Linear (Code machine effect sequence require require_eq fetch lookup_eq continue_eq
  store store_trace store_iff)
open Flow.Effect (Implements)
variable {h t u : World} {v : V} {id : ObjectId} {args : List V}
  {strict helper locale : Bool} {source : Receiver} {p : ObjectLocale.Program}
open Flow.Series (compile)
variable {c : Command} {cs front back : List Command}

def reserveSlot : Command → Code World Unit
  | .save x | .loop x => declare x
  | _ => .done ()

theorem reserve_eq (c h) : store (reserveSlot c) h = prepare h c := by
  cases c with
  | save x | loop x => exact declare_eq x h
  | _ => rfl

theorem series {op : Command → Code World Unit} {rel : World → Command → World → Prop}
    (one : ∀ {h c t}, Exec (op c) h () t ↔ rel h c t) :
    Exec (compile op cs) h () t ↔ ObjectLocale.Trace rel h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [Exec,Flow.VM.execution_iff,Flow.Series.empty]
    constructor
    · rintro rfl; exact .done
    · intro z; cases z; rfl
  | cons c cs ih =>
    rw [Exec,Flow.VM.execution_iff,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .next (one.mp (Flow.VM.execution_iff.mpr first))
        (ih.mp (Flow.VM.execution_iff.mpr rest))
    · intro ok
      cases ok with
      | next first rest =>
        exact ⟨_,Flow.VM.execution_iff.mp (one.mpr first),Flow.VM.execution_iff.mp (ih.mpr rest)⟩

theorem reserve_iff :
    Exec (compile reserveSlot cs) h () t ↔ Prepared h cs t := by
  apply series
  intro h c t
  rw [Exec,store_trace,reserve_eq]

theorem commands_iff : Exec (compile command cs) h () t ↔ Ran h cs t :=
  series command_iff

theorem append {op : Command → Code World Unit} :
    Exec (compile op (front ++ back)) h () t ↔
      ∃ u, Exec (compile op front) h () u ∧ Exec (compile op back) u () t :=
  Flow.Series.trace_append

def run (p : ObjectLocale.Program) : Code World Unit :=
  (compile reserveSlot p.commands).bind fun _ => compile command p.commands

theorem runs : Exec (run p) (initial strict) () t ↔ p.run strict = some t := by
  rw [Exec,Flow.VM.execution_iff,run,Flow.Runs.bind_iff,ObjectLocale.run_iff]
  constructor
  · rintro ⟨⟨⟩,_,setup,rest⟩
    exact ⟨_,reserve_iff.mp (Flow.VM.execution_iff.mpr setup),
      commands_iff.mp (Flow.VM.execution_iff.mpr rest)⟩
  · rintro ⟨_,setup,rest⟩
    exact ⟨(),_,Flow.VM.execution_iff.mp (reserve_iff.mpr setup),
      Flow.VM.execution_iff.mp (commands_iff.mpr rest)⟩

def Checked (helper strict : Bool) (p : ObjectLocale.Program) :=
  p.commands.any Command.observes = true ∧ p.commands.any Command.helper = helper ∧
    ∃ last, Exec (run p) (initial strict) () last

theorem checked_iff : Checked helper strict p ↔ p.Success helper strict := by
  constructor
  · rintro ⟨seen,used,t,ok⟩
    obtain ⟨u,init,steps⟩ := ObjectLocale.run_iff.mp (runs.mp ok)
    exact ⟨seen,used,u,t,init,steps⟩
  · rintro ⟨seen,used,u,t,init,steps⟩
    exact ⟨seen,used,t,runs.mpr (ObjectLocale.run_iff.mpr ⟨u,init,steps⟩)⟩

def Pass (helper strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked helper strict p

theorem pass_iff {effective : String} :
    Pass helper strict effective ↔ ObjectLocale.Pass helper strict effective :=
  ⟨fun ⟨ts,p,lex,r,ok⟩ => ⟨ts,p,lex,r,checked_iff.mp ok⟩,
    fun ⟨ts,p,lex,r,ok⟩ => ⟨ts,p,lex,r,checked_iff.mpr ok⟩⟩

theorem pass {src header body : String} {ts : ObjectLocale.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check helper strict = true) : Pass helper strict (script strict src) :=
  pass_iff.mpr (ObjectLocale.pass bind comment lex read checked)

theorem passBoth {src header body : String} {ts : ObjectLocale.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both helper = true) (mode : Bool) : Pass helper mode (script mode src) :=
  pass_iff.mpr (ObjectLocale.passBoth bind comment lex read checked mode)

end JsProof.Test262.ObjectLocaleComposition
