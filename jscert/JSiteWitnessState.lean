import JSiteWitnessList

/-!
Locations returned by allocation are intrinsic identifiers. They need not
be live in another state. Preserve the two context list spines as well,
so no sequence projection can manufacture a false environment witness.
-/
namespace JsProof.JSCert.Typed.Witness
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

def Collect (P : List T → Prop) (seen : List T) : List Ty → Prop
  | [] => P seen
  | a :: ts => ∀ x, Has a x → Preserved a x → x.ok = true → Collect P (seen ++ [x]) ts

theorem Supplied.width {xs ts} (args : Supplied ts xs) : xs.length = ts.length := by
  induction args with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem Supplied.collect {P : List T → Prop} {ts xs} (args : Supplied ts xs)
    (ok : xs.all T.ok = true) (seen : List T) (h : Collect P seen ts) : P (seen ++ xs) := by
  induction args generalizing seen with
  | nil => rw [List.append_nil]; exact h
  | cons typed pass _ ih =>
    have next := ih (Site.rest ok) (seen ++ [_]) (h _ typed pass (Site.first ok))
    rwa [List.append_assoc,List.singleton_append] at next

theorem assembled {k t ts} (off : required t = false)
    (r : route k (List.length ts) = some (k,List.length ts,"compute"))
    (h : Collect (fun xs => Preserved t ((compute {} k xs).getD (.fault k))) [] ts) :
    Carries k ts t := by
  intro xs args
  rw [← args.width] at r
  apply computeCase r
  · intro on
    exact False.elim (Bool.false_ne_true (off.symm.trans on))
  · intro ok
    exact args.collect ok [] h

theorem pairParts {a b : Ty} {x y : T} (left : Preserved a x) (right : Preserved b y) :
    Preserved (.pair a b) (pair x y) := by
  intro u v eq
  cases eq
  exact ⟨left,right⟩

theorem allocObject : Carries "object_alloc" [.t_state,.t_object] (.pair .t_object_loc .t_state) := by
  apply assembled rfl r323
  intro s typed _ hs obj _ _ _
  obtain ⟨o,e,i,rfl,_,_⟩ := Stored.Frame.isLive (Stored.typed typed) hs
  let l := loc (i.toNat+65536)
  let next := T.node "state" [putKey o l obj,e,.z (i+1)]
  change Preserved (.pair .t_object_loc .t_state) (pair l next)
  exact pairParts (fun _ => by simp [l,loc,T.ok]) (ignored rfl)

theorem newEnvironment {s : T} (typed : Has .t_state s) (hs : s.ok = true)
    {lex : T} (prev : Preserved (.seq .t_env_loc) lex) (entry : T) :
    Preserved (.pair (.seq .t_env_loc) .t_state) (allocEnv s lex entry) := by
  obtain ⟨o,e,i,rfl,_,_⟩ := Stored.Frame.isLive (Stored.typed typed) hs
  let chain := ls (.z i :: lex.args)
  let next := T.node "state" [o,putKey e (.z i) entry,.z (i+1)]
  change Preserved (.pair (.seq .t_env_loc) .t_state) (pair chain next)
  refine pairParts ?_ (ignored rfl)
  apply listRule (xs:=.z i :: lex.args)
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact fun _ => by simp [T.ok]
  · exact prev.2 _ hy

theorem allocDecl : Carries "lexical_env_alloc_decl" [.t_state,.seq .t_env_loc]
    (.pair (.seq .t_env_loc) .t_state) := by
  apply assembled rfl r306
  intro s typed _ hs lex _ prev _
  exact newEnvironment typed hs prev (envDecl nilV)

theorem allocEnvObject : Carries "lexical_env_alloc_object" [.t_state,.seq .t_env_loc,
    .t_object_loc,.t_bool] (.pair (.seq .t_env_loc) .t_state) := by
  apply assembled rfl r307
  intro s typed _ hs lex _ prev _ o _ _ _ b _ _ _
  exact newEnvironment typed hs prev (envObj o b)

theorem initialContext : Carries "execution_ctx_initial" [.t_bool] .t_execution_ctx := by
  apply assembled rfl r186
  intro b _ _ _ _
  exact ⟨[globalEnv],[globalEnv],pre "prealloc_global",b,rfl⟩

theorem sameContext : Carries "execution_ctx_intro_same"
    [.seq .t_env_loc,.t_value,.t_bool] .t_execution_ctx := by
  apply assembled rfl r187
  intro l _ spine ok v _ _ _ x _ _ _ _
  obtain ⟨ys,rfl⟩ := spine.1 rfl ok
  exact ⟨ys,ys,v,x,rfl⟩

theorem lexical : Carries "execution_ctx_with_lex" [.t_execution_ctx,.seq .t_env_loc]
    .t_execution_ctx := by
  apply assembled rfl r192
  intro c _ layout hc lex _ spine ok _
  obtain ⟨_,v,t,b,rfl⟩ := layout hc
  obtain ⟨l,rfl⟩ := spine.1 rfl ok
  exact ⟨l,v,t,b,rfl⟩

theorem lexicalBoth : Carries "execution_ctx_with_lex_same" [.t_execution_ctx,.seq .t_env_loc]
    .t_execution_ctx := by
  apply assembled rfl r193
  intro c _ layout hc lex _ spine ok _
  obtain ⟨_,_,t,b,rfl⟩ := layout hc
  obtain ⟨l,rfl⟩ := spine.1 rfl ok
  exact ⟨l,l,t,b,rfl⟩

theorem locations {xs : List T} (ok : (ls xs).ok = true) :
    Preserved (.seq .t_env_loc) (ls xs) := by
  have all : xs.all T.ok = true := by simpa [ls,T.ok] using ok
  exact listRule fun y p _ => List.all_eq_true.mp all y p

theorem readLexical : Carries "execution_ctx_lexical_env" [.t_execution_ctx] (.seq .t_env_loc) := by
  apply assembled rfl r188
  intro c _ layout ok
  obtain ⟨l,v,t,b,rfl⟩ := layout ok
  exact locations (xs:=l) (Site.first (show [ls l,ls v,t,b].all T.ok = true by simpa [ctx,T.ok] using ok))

theorem readVariable : Carries "execution_ctx_variable_env" [.t_execution_ctx] (.seq .t_env_loc) := by
  apply assembled rfl r191
  intro c _ layout ok
  obtain ⟨l,v,t,b,rfl⟩ := layout ok
  have parts : [ls l,ls v,t,b].all T.ok = true := by simpa [ctx,T.ok] using ok
  exact locations (xs:=v) (Site.first (Site.rest parts))

end JsProof.JSCert.Typed.Witness
