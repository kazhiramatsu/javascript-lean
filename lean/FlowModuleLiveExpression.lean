import FlowModuleLiveMember

/-!
The same continuation handles successful binding reads and propagates
abrupt completions. A nested read uses the first property's result.
Closures update their defining module even after a renamed import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Location Slot Env V slot put UnitSource Graph Cmd)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open ModuleLive (Call Callable)

def invoke (site : Location) : Callable → Call → Code Reply
  | .ordinary (.basic d),.apply
  | .generator d,.generatorNext
  | .classDecl (some d) _,.constructValue
  | .classDecl _ (some d),.staticName => .done (.value (.scalar d))
  | .ordinary (.update x v d),.apply =>
    (assign ⟨site.owner,x⟩ (.scalar v)).bind fun
      | .value _ => .done (.value (.scalar d))
      | .raised e => .done (.raised e)
  | .classDecl ..,.apply => .done (.raised .typeError)
  | _,_ => .blocked "unsupported invocation"

def use (loc : Location) (k : V → Code Reply) : Code Reply :=
  (read loc).bind fun
    | .value v => k v
    | .raised e => .done (.raised e)

def expression (db : Modules.Table) (owner : String) : ModuleLive.Expr → Code Reply
  | .literal d => .done (.value (.scalar d))
  | .name x => read ⟨owner,x⟩
  | .typeOf x => use ⟨owner,x⟩ fun v => .done (.value (ModuleLive.string v.typeName))
  | .property x key => use ⟨owner,x⟩ (member db key)
  | .nested x a b => use ⟨owner,x⟩ fun v =>
    (member db a v).bind fun
      | .value mid => member db b mid
      | .raised e => .done (.raised e)
  | .has key x => use ⟨owner,x⟩ fun
    | .space target => (present db target key).bind fun yes => .done (.value (.scalar (.flag yes)))
    | _ => .blocked "unsupported membership receiver"
  | .call x how => use ⟨owner,x⟩ fun
    | .callable site _ kind => invoke site kind how
    | _ => .blocked "unsupported call target"

theorem invoke_eq (site : Location) (kind : Callable) (how : Call) (s : Env) :
    effect (invoke site kind how) s = ModuleLive.invoke s site kind how := by
  cases kind with
  | ordinary body =>
    cases body with
    | basic => cases how <;> rfl
    | update x v d =>
      cases how with
      | apply =>
        rw [invoke,Flow.Linear.sequence,assign_eq,ModuleLive.invoke]
        rcases ModuleLive.setValue s ⟨site.owner,x⟩ (.scalar v) with _|⟨_|_,_⟩ <;> rfl
      | _ => rfl
  | generator => cases how <;> rfl
  | classDecl val name => cases val <;> cases name <;> cases how <;> rfl

theorem use_eq {s : Env} {owner x : String} {k : V → Code Reply}
    {f : V → ModuleLive.Answer} (next : ∀ v, effect (k v) s = f v) :
    effect (use ⟨owner,x⟩ k) s = ModuleLive.use s owner x f := by
  rw [use,Flow.Linear.sequence,read_eq,ModuleLive.use]
  rcases ModuleLive.get s ⟨owner,x⟩ with _|⟨v⟩|⟨e⟩
  · rfl
  · exact next v
  · rfl

theorem expression_eq (db : Modules.Table) (owner : String) (e : ModuleLive.Expr) (s : Env) :
    effect (expression db owner e) s = ModuleLive.eval db owner s e := by
  cases e with
  | literal => rfl
  | name x =>
    rw [expression,read_eq,ModuleLive.eval]
    cases ModuleLive.get s ⟨owner,x⟩ <;> rfl
  | typeOf => rw [expression,ModuleLive.eval]; apply use_eq; intro; rfl
  | property x key =>
    rw [expression,ModuleLive.eval]
    apply use_eq
    intro v
    rw [member_eq]
    cases ModuleLive.member db s key v <;> rfl
  | nested x a b =>
    rw [expression,ModuleLive.eval]
    apply use_eq
    intro v
    rw [Flow.Linear.sequence,member_eq]
    rcases ModuleLive.member db s a v with _|⟨mid⟩|⟨e⟩
    · rfl
    · change effect (member db b mid) s = _
      rw [member_eq]
      change _ = (ModuleLive.member db s b mid >>= fun c => some (c,s))
      cases ModuleLive.member db s b mid <;> rfl
    · rfl
  | has key x =>
    rw [expression,ModuleLive.eval]
    apply use_eq
    intro v
    cases v with
    | space target =>
      dsimp only
      rw [Flow.Linear.sequence,present_eq]
      cases ModuleLive.hasExport db target key <;> rfl
    | _ => rfl
  | call x how =>
    rw [expression,ModuleLive.eval]
    apply use_eq
    intro v
    cases v with
    | callable site _ kind => exact invoke_eq site kind how s
    | _ => rfl

theorem expression_iff {db : Modules.Table} {owner : String} {e : ModuleLive.Expr}
    {s t : Env} {reply : Reply} :
    Runs machine (expression db owner e) s reply t ↔ ModuleLive.eval db owner s e = some (reply,t) := by
  rw [Flow.Linear.runs_iff,expression_eq]

theorem closure_write {s : Env} {x : String} {old : V} {site : Location}
    (value result : Values.Datum)
    (cell : slot ⟨site.owner,x⟩ s = some (.direct true (some old))) :
    Runs machine (invoke site (.ordinary (.update x value result)) .apply)
      s (.value (.scalar result)) (put s ⟨site.owner,x⟩ (.direct true (some (.scalar value)))) := by
  rw [Flow.Linear.runs_iff,invoke_eq]
  exact ModuleLive.closure_write value result cell

end JsProof.Test262.ModuleLiveComposition
