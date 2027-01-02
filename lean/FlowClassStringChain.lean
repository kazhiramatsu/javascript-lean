import FlowClassStringLink

/-! Successive member calls consume the preceding primitive as receiver.
    A split of the chain identifies both the primitive and the exact heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.CallFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open ArgumentFlow (args_effect)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)

def links (v : Datum) : List Link → Code Datum
  | [] => .done v
  | x :: xs => (link x (.primitive v)).bind fun d => links d xs

theorem links_iff {v xs h d t} : Flow.Runs machine (links v xs) h d t ↔ Follows v xs h d t := by
  induction xs generalizing v h d t with
  | nil =>
    rw [links,Flow.Runs.done_iff]
    exact ⟨fun ⟨eq,s⟩ => eq ▸ s ▸ Follows.done,fun yes => by cases yes; exact ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [links,Flow.Runs.bind_iff]
    refine ⟨fun ⟨_,_,a,b⟩ => .more (link_iff.mp a) (ih.mp b),?_⟩
    intro yes
    cases yes with
    | more a b => exact ⟨_,_,link_iff.mpr a,ih.mpr b⟩

theorem links_append {xs ys v h d t} :
    Flow.Runs machine (links v (xs ++ ys)) h d t ↔
      ∃ a u, Flow.Runs machine (links v xs) h a u ∧ Flow.Runs machine (links a ys) u d t := by
  induction xs generalizing v h d t with
  | nil =>
    refine ⟨fun hit => ⟨v,h,.done,hit⟩,?_⟩
    rintro ⟨a,u,first,rest⟩
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (show Flow.Runs machine (.done v) h a u from first)
    exact rest
  | cons x xs ih =>
    rw [List.cons_append,links,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨b,k,first,rest⟩
      obtain ⟨a,u,mid,last⟩ := ih.mp rest
      exact ⟨a,u,Flow.Runs.bind_iff.mpr ⟨b,k,first,mid⟩,last⟩
    rintro ⟨a,u,left,last⟩
    rw [links,Flow.Runs.bind_iff] at left
    obtain ⟨b,k,first,mid⟩ := left
    exact ⟨b,k,first,ih.mpr ⟨a,u,mid,last⟩⟩

def chain (c : Chain) : Code Datum :=
  (input c.target).bind fun r => (link c.first r).bind fun v => links v c.rest

theorem chain_iff {c h d t} : Flow.Runs machine (chain c) h d t ↔ Called c h d t := by
  rw [chain,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,rx,go⟩
    obtain ⟨v,w,first,tail⟩ := Flow.Runs.bind_iff.mp go
    rw [Flow.Linear.runs_iff,input_effect] at rx
    exact ⟨r,u,v,w,rx,link_iff.mp first,links_iff.mp tail⟩
  rintro ⟨r,u,v,w,rx,first,tail⟩
  refine ⟨r,u,?_,Flow.Runs.bind_iff.mpr ⟨v,w,link_iff.mpr first,links_iff.mpr tail⟩⟩
  rw [Flow.Linear.runs_iff,input_effect]
  exact rx

end JsProof.Test262.StringCalls.CallFlow
