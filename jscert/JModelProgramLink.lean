import JModelBoundProgram

/-!
Link two source contracts without a common parser. The first result
selects the second entry condition. Both parsed programs and both return
values are retained. The second file starts in the exact post-state of
the first one, even if it uses different tokens or returns an exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ReadProgram
open Flow
variable {T P W A B U D : Type} {lexer : String → JsProof.Result T}
  {parser : T → Option P} {left : P → Linear.Code W A} {body : String}
  {read : String → JsProof.Result U} {parse : U → Option D}
  {right : A → D → Linear.Code W B} {input : String}
  {p : P} {q : D} {s t u : W} {a : A} {b : B}
  {pre : W → Prop} {post : W → A → W → Prop}
  {requires : A → W → Prop} {ensures : A → W → B → W → Prop}

def link (left : P → Linear.Code W A) (read : String → JsProof.Result U)
    (parse : U → Option D) (right : A → D → Linear.Code W B) (input : String)
    (p : P) : Linear.Code W (A × D × B) :=
  (left p).bind fun a => (actual read parse (right a) input).bind fun result => .done (a,result)

/-- The caller has to establish the next precondition at the boundary. -/
theorem Total.linked (one : Total lexer parser left body p pre post)
    (two : ∀ a, (∃ s t, pre s ∧ post s a t) →
      Total read parse (right a) input q (requires a) (ensures a))
    (safe : ∀ s a t, pre s → post s a t → requires a t) :
    Total lexer parser (link left read parse right input) body p pre
      (fun s result u => result.2.1 = q ∧
        ∃ mid, post s result.1 mid ∧ ensures result.1 mid result.2.2 u) := by
  refine ⟨one.live,?_⟩
  intro s valid
  obtain ⟨a,t,trace,given⟩ := one.all _ valid
  obtain ⟨b,u,next,more⟩ := (two a ⟨s,t,valid,given⟩).all _ (safe _ _ _ valid given)
  obtain ⟨parsed,ran⟩ := actual_iff.mp trace
  refine ⟨(a,q,b),u,actual_iff.mpr ⟨parsed,?_⟩,rfl,t,given,more⟩
  exact VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨a,t,VM.execution_iff.mp ran,Runs.bind_iff.mpr ⟨(q,b),u,VM.execution_iff.mp next,.done⟩⟩)

theorem link_iff :
    Trace (actual lexer parser (link left read parse right input) body) s (p,a,q,b) u ↔
    ∃ mid, Trace (actual lexer parser left body) s (p,a) mid ∧
      Trace (actual read parse (right a) input) mid (q,b) u := by
  constructor
  · intro all
    obtain ⟨parsed,run⟩ := actual_iff.mp all
    obtain ⟨_,mid,first,rest⟩ := Runs.bind_iff.mp (VM.execution_iff.mp run)
    obtain ⟨_,_,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp last
    cases eq
    exact ⟨mid,actual_iff.mpr ⟨parsed,VM.execution_iff.mpr first⟩,VM.execution_iff.mpr second⟩
  · rintro ⟨mid,first,second⟩
    obtain ⟨parsed,run⟩ := actual_iff.mp first
    exact actual_iff.mpr ⟨parsed,VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨a,mid,VM.execution_iff.mp run,Runs.bind_iff.mpr ⟨(q,b),u,VM.execution_iff.mp second,.done⟩⟩)⟩

theorem Total.restrict {domain : W → Prop} {result : W → A → W → Prop}
    (ok : Total lexer parser left body p pre post) (live : ∃ s, domain s)
    (entry : ∀ s, domain s → pre s)
    (exit : ∀ s a t, domain s → post s a t → result s a t) :
    Total lexer parser left body p domain result := by
  refine ⟨live,?_⟩
  intro s valid
  obtain ⟨answer,final,ran,ok⟩ := ok.all s (entry s valid)
  exact ⟨answer,final,ran,exit _ _ _ valid ok⟩

theorem Total.transfer {other : W → Prop} {after : W → B → W → Prop}
    (one : Total lexer parser left body p pre post)
    {callee : D → Linear.Code W B}
    (two : Total read parse callee input q other after)
    (entry : ∀ s a t, pre s → post s a t → other t) :
    Total lexer parser (link left read parse (fun _ => callee) input) body p pre
      (fun s result u => result.2.1 = q ∧
        ∃ mid, post s result.1 mid ∧ after mid result.2.2 u) :=
  one.linked (requires := fun _ => other) (ensures := fun _ => after) (fun _ _ => two) entry

theorem blocked_right
    (first : Trace (actual lexer parser left body) s (p,a) t)
    (stuck : ∀ y z, ¬ Trace (actual read parse (right a) input) t y z) :
    ¬ Trace (actual lexer parser (link left read parse right input) body) s (p,a,q,b) u := by
  intro run
  obtain ⟨_,head,tail⟩ := link_iff.mp run
  obtain ⟨_,rfl⟩ := first.unique head
  exact stuck _ _ tail

end JsProof.JSCert.Registered.ReadProgram
