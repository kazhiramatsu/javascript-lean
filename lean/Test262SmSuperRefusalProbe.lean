import Test262SmSuperRefusalInstance

/-!
Each write refusal holds independently of the attempt's numeric value. Getter calls occur only in the subsequent explicit reads, with the same receiver after the fresh TypeError allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRefusal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

namespace Own

def calls (v : Values3) : Calls Unit := fun f recv args h =>
  if recv = .object 17 ∧ args = [] then
    match f with
    | 19 => (.normal (num v.second),h)
    | 23 => (.normal (num v.fourth),h)
    | _ => (.typeError,h)
  else
    if recv = .object 17 ∧ args.length = 1 ∧ (f = 21 ∨ f = 25) then
      (.normal .undef,h)
    else (.typeError,h)

structure Probe (v : Values3) (h : Store) (method field : String) (f attempt : Nat) (observed : V) :
    Prop where
  receiver : h.node 17 = some (x4 v.first)
  called : Finds h 17 method f 2
  reject : Fails h 11 17 field (num attempt)
  abrupt : Assignment.Executes (action true 11 17 field (num attempt)) h (.typeError,h)
  handled : Caught true h
  kept : (after h).node 17 = some (x4 v.first)
  read : Get (calls v) (after h) 17 (key field) (.object 17) 1 (.normal observed,after h)

structure Ready (v : Values3) (h : Store) : Prop where
  root : h.node 0 = some FunctionNew.root
  error : h.node 8 = some SmSuperAbsent.proto
  home : h.node 11 = some p4
  receiver : h.node 17 = some (x4 v.first)

theorem Ready.kept {v h} (r : Ready v h) : Ready v (after h) :=
  ⟨Heap.allocate_preserves r.root _,Heap.allocate_preserves r.error _,
    Heap.allocate_preserves r.home _,Heap.allocate_preserves r.receiver _⟩

theorem Ready.failed {v h method field f attempt observed}
    (r : Ready v h) (absent : FunctionNew.root.own (key field) = none)
    (separate : (x4 v.first).own (key method) = none)
    (hit : p4.own (key method) = some (ClassDefinition.method f))
    (block : WriteData h (key field) (num attempt) (.object 17) (.normal false,h))
    (read : Get (calls v) (after h) 17 (key field) (.object 17) 1 (.normal observed,after h)) :
    Probe v h method field f attempt observed := by
  have err := conflict r.home rfl r.root absent block
  exact ⟨r.receiver,⟨_,.parent r.receiver separate rfl (.own r.home hit),.data⟩,
    err,err.eval true,caught _ r.error,r.kept.receiver,read⟩

theorem one {v h} (r : Ready v h) (n : Nat) :
    Probe v h "f1" "prop1" 13 n (num v.first) :=
  r.failed rfl rfl rfl
    (.readonly (old:=num v.first) (e:=false) (c:=true) r.receiver rfl)
    ⟨_,.own (d:=(data v.first).complete) r.kept.receiver rfl,.data⟩

theorem two {v h} (r : Ready v h) (n : Nat) :
    Probe v h "f2" "prop2" 14 n (num v.second) :=
  r.failed rfl rfl rfl
    (.accessor (g:=some 19) (s:=none) (e:=false) (c:=true) r.receiver rfl)
    ⟨_,.own (d:=getOnly.complete) r.kept.receiver rfl,
      .getter (g:=19) (s:=none) (e:=false) (c:=true)⟩

theorem three {v h} (r : Ready v h) (n : Nat) :
    Probe v h "f3" "prop3" 15 n .undef :=
  r.failed rfl rfl rfl
    (.accessor (g:=none) (s:=some 21) (e:=false) (c:=true) r.receiver rfl)
    ⟨_,.own (d:=setOnly.complete) r.kept.receiver rfl,.missing⟩

theorem four {v h} (r : Ready v h) (n : Nat) :
    Probe v h "f4" "prop4" 16 n (num v.fourth) :=
  r.failed rfl rfl rfl
    (.accessor (g:=some 23) (s:=some 25) (e:=false) (c:=true) r.receiver rfl)
    ⟨_,.own (d:=pair.complete) r.kept.receiver rfl,
      .getter (g:=23) (s:=some 25) (e:=false) (c:=true)⟩

structure Trace (x : String) (p : Trial) : Prop where
  created : Created x p.initial.first
  first : Probe p.initial (instanceHeap x p.initial.first) "f1" "prop1" 13 p.data (num p.initial.first)
  second : Probe p.initial (after (instanceHeap x p.initial.first))
    "f2" "prop2" 14 p.getter (num p.initial.second)
  third : Probe p.initial (after (after (instanceHeap x p.initial.first)))
    "f3" "prop3" 15 p.setter .undef
  fourth : Probe p.initial (after (after (after (instanceHeap x p.initial.first))))
    "f4" "prop4" 16 p.pair (num p.initial.fourth)

theorem run (x : String) (p : Trial) : Trace x p := by
  have r : Ready p.initial (instanceHeap x p.initial.first) := ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨create _ _,one r _,two r.kept _,three r.kept.kept _,four r.kept.kept.kept _⟩

end Own

end JsProof.Test262.SmSuperRefusal
