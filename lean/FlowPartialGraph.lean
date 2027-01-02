import FlowPartialRules

/-!
Rules for calls through resolved names in a linked module. Lexical
imports are installed before executing the body. Argument evaluation
uses the caller's frame and the contract receives the resulting world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Partial

variable {m : Module} {inv : Invariant} {sys : Machine}
  {h : Heap} {frame : Frame} {r : Val} {post : Post World Reply}
  {s u : World} {name : String} {id : Nat} {ss : List Stmt} {cs : Contracts}

theorem Local.installed {xs : Graph.Bindings} :
    Local sys inv (Act.finishCall (execList m (Graph.install xs ++ ss))) post ⟨h,[frame],r⟩ ↔
    Local sys inv (Act.finishCall (execList m ss)) post ⟨h,[Graph.extend xs frame],r⟩ := by
  induction xs generalizing frame with
  | nil => rfl
  | cons x more ih =>
    obtain ⟨label,i⟩ := x
    rw [Graph.install,List.cons_append,Graph.extend,← ih]
    rfl

theorem compiled_body {us : Graph.Units} {file : Graph.UnitSource} {fn : Decl} {c : Contract} :
    Body m cs inv (Graph.compile us file fn) c ↔
    ∀ heap recv args, c.pre heap recv args →
      Local (guarded m cs) (calls m cs inv) (Act.finishCall (execList m fn.body))
        (Conditions.target c heap recv args)
        ⟨heap,[Graph.extend (Graph.bindings us file fn.params)
          (Env.params fn.params args)],recv⟩ := by
  exact ⟨fun body _ _ _ ok => Local.installed.mp (body _ _ _ ok),
    fun proof _ _ _ ok => Local.installed.mpr (proof _ _ _ ok)⟩

theorem Local.namedCall {es : List Expr} {vs : List Val}
    (lookup : Module.lookup m s name = some (.object id))
    (args : Runs (silent (expand m)) (arguments m es) s (.ok vs) u)
    (send : Local sys inv (.send (.invoke id .undef vs)) post u) :
    Local sys inv (eval m (.call (.ident name) es)) post s := by
  have get : Runs (silent (expand m)) ((Operand.ref (.localVar name)).get m) s
      (.ok (.object id)) s := by
    change Runs _ (Act.localValue m name) _ _ _
    apply Runs.read
    rw [Module.lookup_iff.mp lookup]
    exact .done
  rw [eval,force,Act.bind,bind_iff,evaluate]
  change Local _ _ (rvalue (callTarget m (.ref (.localVar name)) (arguments m es))) _ _
  rw [rvalue,Act.bind,bind_iff,callTarget,Act.bind,bind_iff,silent_iff get]
  dsimp only
  rw [Act.bind,bind_iff,silent_iff args]
  apply send.consequence
  intro out t ok
  cases out <;> exact ok

theorem Local.returned {e : Expr}
    (expression : Local sys inv (eval m e)
      (fun out t => ∃ v, out = .ok v ∧ post (.ok v) t) s) :
    Local sys inv (Act.finishCall (execList m (.ret e :: ss))) post s := by
  rw [Act.finishCall,bind_iff,execList,Act.bind,bind_iff,exec,Act.bind,bind_iff]
  apply expression.consequence
  rintro out t ⟨v,rfl,yes⟩
  exact yes

theorem GraphResult.target {files : List Graph.File} {img : Graph.Image}
    (g : GraphResult files img cs) {file : Graph.UnitSource} {edge : Graph.Edge}
    (used : file ∈ img.units) (hit : edge ∈ Graph.targets file) :
    let i := Graph.slot img.units edge
    ∃ d c, Module.functionAt img.code i = some d ∧
      (edge.imported = true → d.exported = true) ∧ contractAt cs i = some c ∧
      c.name = edge.target ∧ c.live img.code ∧
      ∀ w recv xs, c.pre w.heap recv xs →
        Valid (guarded img.code cs) (Conditions.entryCall i recv xs) (c.ensures w recv xs) w := by
  obtain ⟨_,d,found,named,visible⟩ := g.linked.resolved file used edge hit
  obtain ⟨c,listed,title,live,yes⟩ := g.checked.all _ _ found
  exact ⟨d,c,found,visible,listed,title.trans named,live,yes⟩

end JsProof.Flow.Partial
