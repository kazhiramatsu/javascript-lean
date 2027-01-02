import JSourceCallPositionLoop

/-!
A reset carries both the condition that the VM requests and the
source update that can lead to the second request. No span is returned
for an ordinary assignment, even one whose spelling is x=false.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallOrder (pathFor atPath)
variable {doc : Document} {jump : Bool} {id : Nat}

structure Loop where
  keyword : Nat
  test : Nat
  assign : Nat
  equals : Nat
  literal : Nat
  deriving Repr, DecidableEq

def Loop.stop (s : Loop) := s.literal + 5

def readLoop (doc : Document) (n : Nat) : Option Loop := do
  some ⟨← byte doc n,← byte doc (n+3),← byte doc (n+5),← byte doc (n+6),← byte doc (n+7)⟩

def locateLoop (doc : Document) (path : List Nat) (cmd : Nat) : Option Loop := do
  let some (.call p _) := atPath doc.tree path | none
  let some (.reset _) := p.cmds[cmd]? | none
  readLoop doc (shift doc.tree path p cmd)

def loopAt (source : String) (id cmd : Nat) : Option Loop := do
  let doc ← index source
  let path ← pathFor doc.tree id
  locateLoop doc path cmd

structure LoopLocated (source : String) (doc : Document) (n : Nat) (s : Loop) : Prop where
  keyword : Anchor source doc n .loop s.keyword
  test : Anchor source doc (n+3) .x s.test
  assign : Anchor source doc (n+5) .x s.assign
  equals : Anchor source doc (n+6) .eq s.equals
  literal : Anchor source doc (n+7) .no s.literal

variable {n : Nat} {s : Loop}

theorem LoopLocated.result (h : LoopLocated source doc n s) : readLoop doc n = some s := by
  simp only [readLoop,h.keyword.position,h.test.position,h.assign.position,h.equals.position,
    h.literal.position]
  rfl

theorem LoopLocated.order (h : LoopLocated source doc n s) (ready : Indexed source doc) :
    s.keyword < s.test ∧ s.test < s.assign ∧ s.assign < s.equals ∧ s.equals < s.literal ∧
    s.stop ≤ source.utf8ByteSize :=
  ⟨ready.ordered (Nat.lt_add_of_pos_right (by decide)) h.keyword h.test,
    ready.ordered (by omega) h.test h.assign,ready.ordered (by omega) h.assign h.equals,
    ready.ordered (by omega) h.equals h.literal,h.literal.bound⟩

theorem Indexed.loop (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args))
    (hit : p.cmds[i]? = some (.reset jump)) :
    ∃ site, locateLoop doc path i = some site ∧
      LoopLocated source doc (shift doc.tree path p i) site := by
  have marked := loop_marks found hit
  obtain ⟨key,a⟩ := ready.anchor marked.keyword
  obtain ⟨test,b⟩ := ready.anchor marked.test
  obtain ⟨write,c⟩ := ready.anchor marked.assign
  obtain ⟨eq,d⟩ := ready.anchor marked.equals
  obtain ⟨value,e⟩ := ready.anchor marked.literal
  have seen : LoopLocated source doc (shift doc.tree path p i) ⟨key,test,write,eq,value⟩ :=
    ⟨a,b,c,d,e⟩
  exact ⟨_,by rw [locateLoop,found]; dsimp only; rw [hit]; exact seen.result,seen⟩

theorem locateLoop_iff (ready : Indexed source doc) :
    locateLoop doc path i = some s ↔ ∃ p args jump,
      atPath doc.tree path = some (.call p args) ∧ p.cmds[i]? = some (.reset jump) ∧
      LoopLocated source doc (shift doc.tree path p i) s := by
  constructor
  · intro result
    cases found : atPath doc.tree path with
    | none => rw [locateLoop,found] at result; cases result
    | some t =>
      cases t with
      | input => rw [locateLoop,found] at result; cases result
      | call p args =>
        cases hit : p.cmds[i]? with
        | none => simp [locateLoop,found,hit] at result
        | some cmd =>
          cases cmd with
          | write => simp [locateLoop,found,hit] at result
          | reset jump =>
            obtain ⟨s',ran,proof⟩ := ready.loop found hit
            cases Option.some.inj (ran.symm.trans result)
            exact ⟨p,args,jump,rfl,hit,proof⟩
  · rintro ⟨p,args,jump,found,hit,h⟩
    rw [locateLoop,found]; dsimp only; rw [hit]; exact h.result

theorem loopAt_iff :
    loopAt source id i = some s ↔ ∃ doc path p args jump,
      Indexed source doc ∧ pathFor doc.tree id = some path ∧
      atPath doc.tree path = some (.call p args) ∧ p.cmds[i]? = some (.reset jump) ∧
      LoopLocated source doc (shift doc.tree path p i) s := by
  unfold loopAt
  constructor
  · intro result
    obtain ⟨doc,hit,more⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨path,item,rest⟩ := Option.bind_eq_some_iff.mp more
    have valid := index_iff.mp hit
    obtain ⟨p,args,jump,term,loc⟩ := (locateLoop_iff valid).mp rest
    exact ⟨doc,path,p,args,jump,valid,item,term,loc⟩
  · rintro ⟨doc,path,p,args,jump,ready,item,term,hit,loc⟩
    exact Option.bind_eq_some_iff.mpr ⟨doc,index_iff.mpr ready,
      Option.bind_eq_some_iff.mpr ⟨path,item,(locateLoop_iff ready).mpr ⟨p,args,jump,term,hit,loc⟩⟩⟩

theorem Indexed.update (ready : Indexed source doc) (slot : pathFor doc.tree id = some path)
    (found : atPath doc.tree path = some (.call p args))
    (hit : p.cmds[i]? = some (.reset jump)) :
    ∃ site, loopAt source id i = some site ∧ LoopLocated source doc (shift doc.tree path p i) site := by
  obtain ⟨site,_,loc⟩ := ready.loop found hit
  exact ⟨site,loopAt_iff.mpr ⟨doc,path,p,args,jump,ready,slot,found,hit,loc⟩,loc⟩

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.LoopLocated.result
#print axioms JsProof.JSCert.Source.CallPosition.LoopLocated.order
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.loop
#print axioms JsProof.JSCert.Source.CallPosition.locateLoop_iff
#print axioms JsProof.JSCert.Source.CallPosition.loopAt_iff
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.update
