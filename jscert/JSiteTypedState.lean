import JSiteTypedObjects

/-!
All constructors yielding a state, environment record, or context. The
fresh allocation lemmas cover both components of the returned pair.
The context theorem also identifies the receiver and Boolean flag.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem writeObject : Produces "object_write" [.t_state,.t_object_loc,.t_object] .t_state := by
  apply assembled r373
  intro s frame hs l _ _ obj entry ok
  exact Frame.write frame hs l (entry ok)

theorem writeEnv : Produces "env_record_write" [.t_state,.t_env_loc,.t_env_record] .t_state := by
  apply assembled r182
  intro s frame hs l _ _ e entry _
  exact Frame.assign frame hs l entry

theorem writeDeclaration : Produces "env_record_write_decl_env"
    [.t_state,.t_env_loc,.t_string,.t_mutability,.t_value] .t_state := by
  apply assembled r183
  intro s frame hs l _ _ x _ _ m _ _ v _ _
  let e := getKey (s.atN 1) l
  change Frame (if e.tag == "env_record_decl" then
    envWrite s l (envDecl (putKey (e.atN 0) x (pair m v))) else s)
  split
  · exact Frame.assign frame hs l (.decl _)
  · exact frame

theorem decl : Produces "env_record_decl" [.t_decl_env_record] .t_env_record := by
  intro _ args
  cases args with
  | @cons _ d _ _ _ tail =>
    cases tail
    exact stored (xs:=[d]) r180 (EnvEntry.decl d)

theorem envObject : Produces "env_record_object" [.t_object_loc,.t_bool] .t_env_record := by
  intro _ args
  cases args with
  | @cons _ l _ _ locOk tail =>
    cases tail with
    | @cons _ b _ _ _ last =>
      cases last
      cases clean : l.ok with
      | false => simp [op,clean]; exact EnvEntry.rejected _
      | true => exact stored (xs:=[l,b]) r181 (EnvEntry.object l b (locOk clean))

theorem bothStable {a b : Ty} {x y : T} (left : Stable a x) (right : Stable b y) :
    Stable (.pair a b) (pair x y) := by
  refine ⟨fun _ _ => ⟨x,y,rfl⟩,?_⟩
  intro u v eq
  cases eq
  exact ⟨left,right⟩

theorem lexicalChain (xs : List T) : Stable (.seq .t_env_loc) (ls xs) :=
  ⟨fun _ _ => ⟨xs,rfl⟩,fun _ _ => trivial⟩

theorem newEnvironment {s entry : T} (frame : Frame s) (hs : s.ok = true) (lex : T)
    (valid : EnvEntry entry) : Stable (.pair (.seq .t_env_loc) .t_state) (allocEnv s lex entry) := by
  obtain ⟨o,e,i,rfl,heap,env⟩ := frame.isLive hs
  let chain := ls (.z i :: lex.args)
  let next := T.node "state" [o,putKey e (.z i) entry,.z (i+1)]
  change Stable (.pair (.seq .t_env_loc) .t_state) (pair chain next)
  exact bothStable (lexicalChain _)
    (show Frame next from Frame.live (i+1) heap (env.put (.z i) valid))

theorem allocDecl : Produces "lexical_env_alloc_decl" [.t_state,.seq .t_env_loc]
    (.pair (.seq .t_env_loc) .t_state) := by
  apply assembled r306
  intro s frame hs lex _ _
  exact newEnvironment frame hs lex (.decl nilV)

theorem allocEnvObject : Produces "lexical_env_alloc_object" [.t_state,.seq .t_env_loc,
    .t_object_loc,.t_bool] (.pair (.seq .t_env_loc) .t_state) := by
  apply assembled r307
  intro s frame hs lex _ _ l locOk hl b _ _
  exact newEnvironment frame hs lex (.object l b (locOk hl))

theorem allocObject : Produces "object_alloc" [.t_state,.t_object] (.pair .t_object_loc .t_state) := by
  apply assembled r323
  intro s frame hs obj valid ho
  obtain ⟨o,e,i,rfl,heap,env⟩ := Frame.isLive frame hs
  let l := loc (i.toNat+65536)
  let next := T.node "state" [putKey o l obj,e,.z (i+1)]
  change Stable (.pair .t_object_loc .t_state) (pair l next)
  exact bothStable (a:=.t_object_loc) (b:=.t_state) (fun _ => ⟨_,rfl⟩)
    (Frame.live (i+1) (heap.put l (valid ho)) env)

theorem initialContext : Produces "execution_ctx_initial" [.t_bool] .t_execution_ctx := by
  apply unary r186
  intro x h ok _
  obtain ⟨b,rfl⟩ := h ok
  exact ⟨[globalEnv],[globalEnv],Objects.Value.object 21,b,rfl⟩

theorem sameContext : Produces "execution_ctx_intro_same"
    [.seq .t_env_loc,.t_value,.t_bool] .t_execution_ctx := by
  apply typedTriple r187
  intro l v x env val h hl good ok _
  obtain ⟨xs,rfl⟩ := env.1 rfl hl
  obtain ⟨raw,rfl⟩ := val good
  obtain ⟨b,rfl⟩ := h ok
  exact ⟨xs,xs,raw,b,rfl⟩

theorem lexical : Produces "execution_ctx_with_lex" [.t_execution_ctx,.seq .t_env_loc]
    .t_execution_ctx := by
  apply binary r192
  intro c lex layout env hc hl _
  obtain ⟨xs,rfl⟩ := env.1 rfl hl
  obtain ⟨_,v,t,b,rfl⟩ := layout hc
  exact ⟨xs,v,t,b,rfl⟩

theorem lexicalBoth : Produces "execution_ctx_with_lex_same" [.t_execution_ctx,.seq .t_env_loc]
    .t_execution_ctx := by
  apply binary r193
  intro c lex layout env hc hl _
  obtain ⟨xs,rfl⟩ := env.1 rfl hl
  obtain ⟨_,_,t,b,rfl⟩ := layout hc
  exact ⟨xs,xs,t,b,rfl⟩

theorem lexicalRead : Produces "execution_ctx_lexical_env" [.t_execution_ctx] (.seq .t_env_loc) := by
  apply unary r188
  intro x h ok
  obtain ⟨l,_,_,_,rfl⟩ := h ok
  exact lexicalChain l

theorem variableRead : Produces "execution_ctx_variable_env" [.t_execution_ctx] (.seq .t_env_loc) := by
  apply unary r191
  intro x h ok
  obtain ⟨_,v,_,_,rfl⟩ := h ok
  exact lexicalChain v

end JsProof.JSCert.Typed.Stored
