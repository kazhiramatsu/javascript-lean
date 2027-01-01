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

/-- The argument and its own data property may independently be
nullish. A present method must be this module's owner function. -/
def Resolves (h : Heap) (arg answer : Val) : Prop :=
  (nullish arg = true ∧ answer = .undef) ∨
    ∃ i o method w e c, arg = .object i ∧ Own m h i o field (.data method w e c) ∧
      (nullish method = true ∨ method = .object 1) ∧
      answer = if nullish method then .undef else .object i

theorem unique {h : Heap} {arg x y : Val} (a : Resolves h arg x) (b : Resolves h arg y) :
    x = y := by
  rcases a with ⟨a,rfl⟩ | ⟨i,o,v,w,e,c,rfl,hit,_,rfl⟩
  · rcases b with ⟨_,rfl⟩ | ⟨j,_,_,_,_,_,rfl,_⟩
    · rfl
    · cases a
  · rcases b with ⟨b,_⟩ | ⟨j,p,t,_,_,_,eq,data,_,rfl⟩
    · cases b
    · cases eq
      have same := Option.some.inj (hit.node.symm.trans data.node)
      cases same
      cases Option.some.inj (hit.field.symm.trans data.field)
      rfl

def spec : Contract where
  name := "maybe"
  pre := fun h _ args => ∃ answer, Resolves h (args.headD .undef) answer
  post := fun h _ args out after => after = h ∧
    ∀ answer, Resolves h (args.headD .undef) answer → out = .ok answer

def contracts := [self,spec]
abbrev sys := guarded m contracts
def entry : Decl := ⟨"owner",[],true,[.ret .self]⟩
def target : Expr := .chain (.ident "obj") [.get true field,.call true []]
def decl : Decl := ⟨"maybe",["obj"],true,[.ret target]⟩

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

theorem access {s : World} {v y : Val} (found : Module.lookup m s "obj" = some v)
    (ok : Resolves s.heap v y) : Runs sys (eval m target) s (.ok y) s := by
  have base := Runs.localValue (sys := sys) found
  rcases ok with ⟨missing,rfl⟩ | ⟨i,o,fn,w,e,c,rfl,hit,allowed,rfl⟩
  · exact Runs.value (Runs.chain_cut base rfl missing)
  have read := Own.read (sys := sys) (s := s) hit
  apply Runs.value
  refine Runs.chain_continue (o := .ref (.localVar "obj")) (u := s) .done
    (x := .object i) (w := s) ?_ rfl (p := .ref (.member (.object i) (keyValue field)))
    (z := s) .done ?_
  · exact base
  · rw [chainLinks,chainStep]
    apply Runs.thenDo (a := fn) (u := s) read
    rcases allowed with missing | rfl
    · rw [missing]
      exact .done
    · apply Runs.thenDo (a := .value (.object i)) (u := s)
      · rw [chainAction]
        apply Runs.rvalue
        exact Runs.thenDo (a := []) .done (owner_call s (.object i))
      · exact .done

theorem maybe_ok : Satisfies m contracts decl spec := by
  refine ⟨rfl,?_,?_⟩
  -- Witness the branch that invokes the method.
  · have keyOK : field.Valid := (JsProof.Values.Datum.wellFormed_iff (.text [102])).mp rfl
    have valid : validValue (Module.initial m).heap (.object 1) := ⟨_,rfl⟩
    obtain ⟨h,i,o,ext,live,hit⟩ := Own.witness m field (.data (.object 1) true true true) keyOK valid
    refine ⟨h,.undef,[.object i],⟨.inr ext,trivial,?_⟩,.object i,.inr ⟨i,o,.object 1,true,true,true,rfl,hit,.inr rfl,rfl⟩⟩
    intro v mem
    cases List.mem_singleton.mp mem
    exact live
  rintro h r args ⟨answer,ok⟩
  let s : World := ⟨h,[Env.params ["obj"] args],r⟩
  have found : Module.lookup m s "obj" = some (args.headD .undef) := by cases args <;> rfl
  exact ⟨_,s,Runs.returned (access found ok),rfl,fun _ other => congrArg Except.ok (unique ok other)⟩

theorem checked : Verified m contracts :=
  ⟨(by intro bad; cases bad),(by decide +kernel),.cons owner_ok (.cons maybe_ok .nil)⟩

end UserProof
