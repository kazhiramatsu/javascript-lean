import FlowModuleLiveTrace
import Test262LiveCertificate

/-!
The source graph is instantiated in source order. Its bodies then run
in dependency order. The VM stores the final binding history, including
all writes made by evaluated assertion operands and imported closures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Location Slot Env V slot put UnitSource Graph Cmd)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open ModuleLive (database Orders exactOrder)

def program (g sorted : Graph) : Code Unit :=
  (instantiate (database g) g).bind fun _ => compile (database g) sorted

def Executed (g sorted : Graph) (last : Env) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (program g sorted) []) (Flow.VM.start (.done ()) last)

def Evaluated (g : Graph) (entry : String) (last : Env) : Prop :=
  Modules.Links (database g) entry .ready ∧
  ∃ sorted, Orders g [] [.visit entry] sorted ∧ exactOrder g sorted = true ∧
    Executed g sorted last

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest g last, files = entry :: rest ∧ ModuleLive.Parse.graph files = some g ∧
    Evaluated g entry.name last

variable {entry : String} {g sorted : Graph} {last : Env} {files : List Modules.File}

theorem execute_iff : Executed g sorted last ↔
    ∃ start, Created (database g) [] g start ∧ Trace (database g) start sorted last := by
  rw [Executed,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,start,decl,run⟩
    exact ⟨start,Flow.VM.execution_iff.mpr decl,Flow.VM.execution_iff.mpr run⟩
  · rintro ⟨start,decl,run⟩
    exact ⟨(),start,Flow.VM.execution_iff.mp decl,Flow.VM.execution_iff.mp run⟩

theorem evaluated_iff : Evaluated g entry last ↔
    Modules.Links (database g) entry .ready ∧
    ∃ start sorted, ModuleLive.instantiate (database g) g = some start ∧
      Orders g [] [.visit entry] sorted ∧ exactOrder g sorted = true ∧
      ModuleLive.Runs (database g) start sorted last := by
  constructor
  · rintro ⟨link,order,orders,ok,run⟩
    obtain ⟨start,decl,trace⟩ := execute_iff.mp run
    exact ⟨link,start,order,instantiate_iff.mp decl,orders,ok,trace_iff.mp trace⟩
  · rintro ⟨link,start,order,decl,orders,ok,run⟩
    exact ⟨link,order,orders,ok,execute_iff.mpr
      ⟨start,instantiate_iff.mpr decl,trace_iff.mpr run⟩⟩

theorem Evaluated.unique {other : Env} (h : Evaluated g entry last)
    (k : Evaluated g entry other) : last = other := by
  obtain ⟨_,first,ord,_,run⟩ := h
  obtain ⟨_,second,ord',_,run'⟩ := k
  cases ord.unique ord'
  obtain ⟨s,a,b⟩ := execute_iff.mp run
  obtain ⟨t,c,d⟩ := execute_iff.mp run'
  cases a.unique c
  exact b.unique d

theorem Evaluated.once (h : Evaluated g entry last) :
    ∃ order, Executed g order last ∧ Modules.distinct (order.map UnitSource.name) = true ∧
      order.length = g.length ∧ ∀ other, Orders g [] [.visit entry] other → order = other := by
  obtain ⟨_,order,sorted,exactly,ran⟩ := h
  obtain ⟨distinct,count⟩ := ModuleLive.once exactly
  exact ⟨order,ran,distinct,count,fun _ => sorted.unique⟩

theorem pass_iff : Pass files ↔ ModuleLive.Pass files := by
  constructor
  · rintro ⟨entry,rest,graph,t,eq,read,ran⟩
    obtain ⟨link,s,order,decl,sorted,ok,run⟩ := evaluated_iff.mp ran
    exact ⟨entry,rest,graph,s,order,t,eq,read,link,decl,sorted,ok,run⟩
  · rintro ⟨entry,rest,graph,s,order,t,eq,read,link,decl,sorted,ok,run⟩
    exact ⟨entry,rest,graph,t,eq,read,evaluated_iff.mpr ⟨link,s,order,decl,sorted,ok,run⟩⟩

theorem sound (h : ModuleLive.check files = true) : Pass files :=
  pass_iff.mpr (ModuleLive.sound h)

theorem staged {entry : Modules.File} {rest : List Modules.File} {us : Graph}
    (names : Modules.distinct ((entry::rest).map Modules.File.name) = true)
    (parsed : ModuleLive.Reads (entry :: rest) us)
    (executed : (ModuleLive.complete us entry.name).isSome = true) : Pass (entry::rest) :=
  pass_iff.mpr (ModuleLive.staged names parsed executed)

end JsProof.Test262.ModuleLiveComposition
