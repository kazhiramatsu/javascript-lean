import FlowInput

namespace UserProof
open JsProof.Flow
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev m := FlowInput.program
def field := key "f"
def self : Contract where
  name := "owner"
  pre := fun _ _ _ => True
  post := fun h r _ out after => after = h ∧ out = .ok r

def wrapper (name : String) (keep : Bool) : Contract where
  name := name
  pre := fun h _ args =>
    ∃ i o w e c, args.headD .undef = .object i ∧ Own m h i o field (.data (.object 1) w e c)
  post := fun h _ args out after =>
    after = h ∧ out = .ok (if keep then args.headD .undef else .undef)

def contracts := [self,wrapper "attached" true,wrapper "detached" false]
abbrev sys := guarded m contracts
def member : Expr := .get (.ident "obj") field
def entry : Decl := ⟨"owner",[],true,[.ret .self]⟩
def decl (name : String) (keep : Bool) : Decl :=
  ⟨name,["obj"],true,[.ret (.call (if keep then member else .comma (.lit (num 0)) member) [])]⟩

theorem owner_ok : Satisfies m contracts entry self := by
  refine ⟨rfl,Contract.witness (args := []) (by intro _ bad; cases bad) trivial,?_⟩
  intro h r args _
  exact ⟨_,_,Runs.returned (Runs.thisValue m rfl),rfl,rfl⟩

theorem owner_call (s : World) (r : Val) :
    Runs sys (.send (.invoke 1 r [])) s (.ok r) s := by
  obtain ⟨out,t,ran,post,frames,receiver⟩ := owner_ok.invoke (id := 1) (args := [])
    (s := s) (r := r) rfl rfl trivial
  obtain ⟨heap,res⟩ := post
  have same : t = s := by cases s; cases t; cases heap; cases frames; cases receiver; rfl
  rw [same,res] at ran
  exact ran

theorem wrapper_ok (name : String) (keep : Bool) :
    Satisfies m contracts (decl name keep) (wrapper name keep) := by
  refine ⟨rfl,?_,?_⟩
  · have keyOK : field.Valid := (JsProof.Values.Datum.wellFormed_iff (.text [102])).mp rfl
    have valid : validValue (Module.initial m).heap (.object 1) := ⟨_,rfl⟩
    obtain ⟨h,i,o,ext,live,hit⟩ := Own.witness m field (.data (.object 1) true true true) keyOK valid
    refine ⟨h,.undef,[.object i],⟨.inr ext,trivial,?_⟩,i,o,true,true,true,rfl,hit⟩
    intro v mem
    cases List.mem_singleton.mp mem
    exact live
  · rintro h r args ⟨i,o,w,e,c,eq,hit⟩
    let s : World := ⟨h,[Env.params ["obj"] args],r⟩
    have found : Module.lookup m s "obj" = some (.object i) := by
      rw [← eq]
      cases args <;> rfl
    have read := Own.read (sys := sys) (s := s) hit
    have base := Runs.localValue (sys := sys) found
    cases keep with
    | true =>
      refine ⟨.ok (.object i),s,Runs.returned ?_,rfl,?_⟩
      · exact Runs.callValue (es := []) (base.memberRef field) read .done (owner_call s (.object i))
      · exact congrArg Except.ok eq.symm
    | false =>
      have loaded : Runs sys (eval m member) s (.ok (.object 1)) s := Runs.member base read
      have zero : Runs sys (eval m (.lit (num 0))) s (.ok (num 0)) s := .done
      exact ⟨_,s,Runs.returned (Runs.comma_call (args := []) (zero.comma loaded) .done (owner_call s .undef)),
        rfl,rfl⟩

theorem checked : Verified m contracts :=
  ⟨(by intro bad; cases bad),(by decide +kernel),.cons owner_ok
    (.cons (wrapper_ok "attached" true) (.cons (wrapper_ok "detached" false) .nil))⟩

end UserProof
