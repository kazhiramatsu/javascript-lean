import JModelArraySequenceConstruct

/-!
The comparison reads the freshly allocated array by identity. A natural
number witness is retained for each descriptor without claiming that
binary64 decoding has a unique natural preimage. The executable part
only uses the Number stored at the indexed property.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySequenceVM
open Objects Flow.Counter
open Test262
open Test262.ArraySequence (Memory start counter compared actual assembled currentResult)
open Test262.ArrayOf (initial)
open CountedLoop (value Finished)
open Assign (indexKey)
variable {h : Memory} {id i n : Nat} {o : Object} {s t : Option Bool}
  {strict want ctor : Bool} {xs : List Nat}

def readAt (h : Memory) (id : ObjectId) : Body (Option Bool) := fun i =>
  match (h.node id).bind (fun o => o.own (indexKey i)) with
  | some (.data (.primitive (.number x)) true true true) =>
    .write (some (x.strictEqual (.ofNat i))) (.done ())
  | _ => .blocked "missing numeric element"

def Cell (h : Memory) (id i : Nat) (s t : Option Bool) :=
  (∃ o x, h.node id = some o ∧ o.own (indexKey i) = some (.fresh (value x))) ∧
    does (readAt h id) i s t

theorem readAt_iff (live : h.node id = some o) {x : Nat}
    (hit : o.own (indexKey i) = some (.fresh (value x))) :
    does (readAt h id) i s t ↔ some (compared i x) = t := by
  rw [does,readAt,live,Option.bind_some,hit,trace_iff]
  exact Flow.Runs.write_iff.trans (Flow.Runs.done_iff.trans (and_iff_right rfl))

theorem cell_iff (live : h.node id = some o) :
    Cell h id i s t ↔ ArraySequence.Body o i s t := by
  constructor
  · rintro ⟨⟨u,x,actual,hit⟩,ran⟩
    cases Option.some.inj (live.symm.trans actual)
    cases (readAt_iff live hit).mp ran
    cases same : compared i x with
    | true => exact .same hit same
    | false => exact .different hit same
  · intro yes
    cases yes with
    | same hit eq | different hit eq =>
      exact ⟨⟨_,_,live,hit⟩,(readAt_iff live hit).mpr (congrArg some eq)⟩

def Reads (h : Memory) (id : ObjectId) (strict : Bool) (n : Nat)
    (answer : Option Bool) (last : TopLevel.Env) :=
  ∃ d, Trace (declare strict counter 0) start () d ∧
    Closed strict counter n (Cell h id) 0 n d none last answer ∧
    Finished start counter strict n last

theorem readback {last : TopLevel.Env} (ran : Reads h id strict n t last) :
    Trace (program strict counter n (readAt h id) 0 n) (start,none) () (last,t) := by
  obtain ⟨d,decl,closed,_⟩ := ran
  exact project (fun ok => ok.2) decl closed

theorem observation {last : TopLevel.Env} (ran : Reads h id strict n t last)
    (whereAt : i < n) :
    ∃ d e f r v,
      Trace (declare strict counter 0) start () d ∧
      Trace (fragment strict counter n (readAt h id) 0 i) (d,none) () (e,r) ∧
      Trace (test strict counter n i true) e () e ∧ Cell h id i r v ∧
      Trace (tick strict counter i) e () f ∧
      Trace (fragment strict counter n (readAt h id) (i+1) (n-(i+1))) (f,v) () (last,t) ∧
      Trace (test strict counter n n false) last () last := by
  obtain ⟨d,decl,⟨rows,stop⟩,_⟩ := ran
  have size : n = i + ((n-(i+1))+1) := by
    rw [Nat.add_comm (n-(i+1)),← Nat.add_assoc,Nat.add_sub_of_le whereAt]
  have block : Segment strict counter n (Cell h id) 0 (i+((n-(i+1))+1)) d none last t :=
    Eq.mp (congrArg (fun count => Segment strict counter n (Cell h id) 0 count d none last t) size) rows
  obtain ⟨e,r,before,rest⟩ := Segment.append.mp block
  rw [Nat.zero_add] at rest stop
  cases rest with
  | cons check seen post more =>
    exact ⟨d,e,_,r,_,decl,before.project (fun ok => ok.2),check,seen,post,
      more.project (fun ok => ok.2),stop⟩

def Items (ctor : Bool) (xs : List Nat) (n : Nat) (want : Bool) :=
  ∃ id h, Call initial (actual xs) ctor (assembled xs) id h ∧
    ∀ strict, ∃ last, Reads h id strict n (some want) last

theorem items_iff (small : n ≤ 2^53) :
    Items ctor xs n want ↔ ArraySequence.CreatedAndChecked ctor xs n want := by
  constructor
  · rintro ⟨id,h,created,all⟩
    refine ⟨id,h,call_iff.mp created,fun strict => ?_⟩
    obtain ⟨last,d,head,steps,endEnv⟩ := all strict
    exact ⟨d,last,declare_iff.mp head,(concrete_iff (Nat.zero_le n) small).mp
      ((closed_congr (cell_iff (installed created).2.1)).mp steps),endEnv⟩
  · rintro ⟨id,h,created,all⟩
    have made := call_iff.mpr created
    refine ⟨id,h,made,fun strict => ?_⟩
    obtain ⟨d,last,head,steps,endEnv⟩ := all strict
    exact ⟨last,d,declare_iff.mpr head,(closed_congr (cell_iff (installed made).2.1)).mpr
      ((concrete_iff (Nat.zero_le n) small).mpr steps),endEnv⟩

theorem items_result (ran : Items ctor xs n want)
    (bound : xs.length ≤ Arrays.maxLength) (fit : n ≤ xs.length) :
    currentResult xs n = some want := by
  have safe := Nat.le_trans fit (Nat.le_trans bound (by decide : Arrays.maxLength ≤ 2^53))
  obtain ⟨id,h,made,all⟩ := ran
  obtain ⟨last,seen⟩ := all false
  obtain ⟨declared,final,a,b,c⟩ := (ArraySequence.checked bound fit).fresh false safe
    (env:=start) (key:=counter) rfl rfl rfl
  have traced : Reads h id false n (currentResult xs n) final :=
    ⟨declared,declare_iff.mpr a,(closed_congr (cell_iff (installed made).2.1)).mpr
      ((concrete_iff (Nat.zero_le n) safe).mpr b),c⟩
  exact congrArg Prod.snd (unique (readback traced) (readback seen)).2

end JsProof.JSCert.Registered.ArraySequenceVM
