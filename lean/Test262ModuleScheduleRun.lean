import Test262ModuleScheduleSyntax

/-!
Effects are restricted to fresh log slots. Concatenation requires a
primitive string on both sides. Array writes append to a fresh dense
array. The final comparison is performed when the entry body executes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleSchedule
open Values
open ModuleTraversal (Code Trace)

def Body.source (b : Body) : ModuleTraversal.Source :=
  ⟨b.deps,b.pause.toList.map Prod.fst⟩

def Program.code (p : Program) : Code :=
  (p.name,⟨p.root.deps,[]⟩) :: p.children.map (fun pair => (pair.1,pair.2.source))

def db (code : Code) : Modules.Table :=
  code.map fun (name,src) =>
    (name,.valid (Modules.record (src.imports.map (fun child => .request {name := child} .effect))))

structure Log where
  text : Option Text := none
  entries : Option (List Datum) := none
  deriving Repr

def apply (s : Log) : Effect → Option Log
  | .idle => some s
  | .clear => some {s with entries := some []}
  | .assign xs => some {s with text := some xs}
  | .push xs => do
    let vs ← s.entries
    guard (vs.length < 4294967295)
    return {s with entries := some (vs ++ [.text xs])}
  | .append xs => do
    let prior ← s.text
    guard (prior.length + xs.length ≤ 9007199254740991)
    return {s with text := some (prior ++ xs)}

def Body.effect (b : Body) : Nat → Option Effect
  | 0 => some b.first
  | 1 => b.pause.map Prod.snd
  | _ => none

def action (p : Program) (s : Log) (x : String) (i : Nat) : Option Log := do
  let b ← p.children.lookup x
  apply s (← b.effect i)

def accepts (s : Log) : Expect → Bool
  | .text t => decide (s.text = some t)
  | .array xs => decide (s.entries = some xs)

def checkLog (p : Program) : Log → Trace → Bool
  | _,[] => false
  | s,[(x,i)] => decide (x = p.name ∧ i = 0) && accepts s p.root.expected
  | s,(x,i) :: k :: ks =>
    match action p s x i with
    | none => false
    | some t => checkLog p t (k :: ks)

inductive Matches (s : Log) : Expect → Prop where
  | text : s.text = some t → Matches s (.text t)
  | array : s.entries = some xs → Matches s (.array xs)

theorem accepted {s e} (ok : accepts s e = true) : Matches s e := by
  cases e with
  | text => exact .text (of_decide_eq_true ok)
  | array => exact .array (of_decide_eq_true ok)

inductive Observes (p : Program) : Log → Trace → Prop where
  | stop : Matches s p.root.expected → Observes p s [(p.name,0)]
  | next : action p s x i = some t → Observes p t ks → Observes p s ((x,i)::ks)

theorem observed {p s trace} (ok : checkLog p s trace = true) : Observes p s trace := by
  induction trace generalizing s with
  | nil => cases ok
  | cons pair ks ih =>
    obtain ⟨x,i⟩ := pair
    cases ks with
    | nil =>
      rw [checkLog,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨rfl,rfl⟩,good⟩ := ok
      exact .stop (accepted good)
    | cons k ks =>
      cases step : action p s x i with
      | none => rw [checkLog,step] at ok; contradiction
      | some t =>
        rw [checkLog,step] at ok
        exact .next step (ih ok)

theorem Observes.entry_last {p s trace} (ok : Observes p s trace) :
    ∃ prefixTrace, trace = prefixTrace ++ [(p.name,0)] := by
  induction ok with
  | stop => exact ⟨[],rfl⟩
  | @next s x i t ks _ _ ih =>
    obtain ⟨pre,rfl⟩ := ih
    exact ⟨(x,i) :: pre,rfl⟩

end JsProof.Test262.ModuleSchedule
