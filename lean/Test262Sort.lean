import Test262SortExec

/-! Calls are justified by ordinary Get of a specific method and by
a complete execution of the bounded array algorithm. Receiver and
argument evaluation order is retained, including any borrowed method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SortScripts
open Objects ArraySort

variable {env : Context} {h t : Realm} {i : ObjectId} {k : Key} {c : Call} {r : Request} {x : V}

def Invoked (env : Context) (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r start work, c.request env h = some (r,start) ∧
    Executes (resolvedOps env) start r result work ∧ work ≤ budget

theorem call_iff (env : Context) (h : Realm) (c : Call) (result : Outcome State V) :
    c.eval env h = some result ↔ Invoked env h c result := by
  rw [Call.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨req,start⟩,ready,done⟩
    obtain ⟨n,steps,room⟩ := invoke_iff.mp done
    exact ⟨req,start,n,ready,steps,room⟩
  · rintro ⟨req,start,n,ready,steps,room⟩
    exact ⟨_,ready,invoke_iff.mpr ⟨n,steps,room⟩⟩

theorem Invoked.deterministic {a b : Outcome State V}
    (left : Invoked env h c a) (right : Invoked env h c b) : a = b :=
  Option.some.inj (((call_iff _ _ _ _).mpr left).symm.trans ((call_iff _ _ _ _).mpr right))

private theorem guarded {P : Prop} [Decidable P] {x : Unit}
    (ok : (guard P : Option Unit) = some x) : P := by
  by_cases yes : P
  · exact yes
  · unfold guard at ok
    rw [ite_eq_right yes] at ok
    cases ok

-- This recovers the checked integer representatives of both accepted
-- operands. Strict equality deliberately identifies the two zero signs.
theorem numeric_input {desc : Bool} {v : V} {k : Int}
    (accepted : numericKey desc v = some (.numeric k)) :
    ∃ (x : Values.Number) (z : Int), v = .primitive (.number x) ∧ k = direction desc z ∧
      z.natAbs ≤ 2^52 ∧ x.strictEqual (.ofInt z) = true := by
  cases v with
  | object | symbol => cases accepted
  | primitive d =>
    cases d with
    | number x =>
      obtain ⟨z,integer,rest⟩ := Assign.bind_some_iff.mp accepted
      obtain ⟨_,small,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      have represented (n : Int)
          (test : (do
            guard (decide (n.natAbs ≤ 2^53) && x.strictEqual (.ofInt n))
            return n : Option Int) = some z) :
          x.strictEqual (.ofInt z) = true := by
        obtain ⟨_,valid,result⟩ := Assign.bind_some_iff.mp test
        have eq : n = z := Option.some.inj result
        have exactValue : (decide (n.natAbs ≤ 2^53) && x.strictEqual (.ofInt n)) = true :=
          guarded valid
        rw [Bool.and_eq_true] at exactValue
        exact eq ▸ exactValue.2
      refine ⟨x,z,rfl,rfl,guarded small,?_⟩
      unfold CallbackScripts.integer at integer
      cases eq : ArraySearch.truncate x with
      | natural n => rw [eq] at integer; exact represented (Int.ofNat n) integer
      | negative n => rw [eq] at integer; exact represented (Int.negSucc n) integer
      | _ => rw [eq] at integer; cases integer
    | _ => cases accepted

theorem numeric_order {desc : Bool} {x y : V} {a b : Int}
    (left : numericKey desc x = some (.numeric a))
    (right : numericKey desc y = some (.numeric b)) :
    ∃ (v w : Values.Number) (i j : Int), x = .primitive (.number v) ∧ y = .primitive (.number w) ∧
      v.strictEqual (.ofInt i) = true ∧ w.strictEqual (.ofInt j) = true ∧
      (if desc then j-i else i-j).natAbs ≤ 2^53 ∧
      le (.numeric a) (.numeric b) =
        (Values.Number.ofInt (if desc then j-i else i-j)).le (Values.Number.ofInt 0) := by
  obtain ⟨v,i,hx,rfl,small,same⟩ := numeric_input left
  obtain ⟨w,j,hy,rfl,bounded,equal⟩ := numeric_input right
  refine ⟨v,w,i,j,hx,hy,same,equal,?_⟩
  cases desc with
  | false => exact ⟨exact_difference small bounded,subtraction_order small bounded⟩
  | true => exact ⟨exact_difference bounded small,reversed_order small bounded⟩

theorem ordered (ok : c.request env h = some (r,t)) :
    ∃ i holder acquired receiver before args,
      evalInput env h c.holder = some (.object i,holder) ∧
      Get (calls env) holder i (key c.method) (.object i) holder.nodes.length
        (.normal (.object (slot c.method)),acquired) ∧
      c.receiver env acquired i = some (receiver,before) ∧
      SearchEffects.evalList (evalInput env) before c.args = some (args,t) ∧
      r = ⟨c.method,receiver,args.head?.getD .undef⟩ := by
  unfold Call.request at ok
  obtain ⟨⟨v,holder⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object id =>
    obtain ⟨⟨result,acquired⟩,read,after⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal target =>
      cases target with
      | object fn =>
        obtain ⟨_,same,tail⟩ := Assign.bind_some_iff.mp after
        have eq : fn = slot c.method := guarded same
        subst fn
        obtain ⟨⟨receiver,before⟩,seen,more⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨⟨args,final⟩,evaluated,done⟩ := Assign.bind_some_iff.mp more
        cases done
        exact ⟨id,holder,acquired,receiver,before,args,first,get_sound read,
          seen,evaluated,rfl⟩
      | _ => cases after
    | _ => cases after
  | _ => cases rest

theorem Invoked.actions (ran : Invoked env h c (.normal x,t)) :
    ∃ req before plan ready middle values result,
      c.request env h = some (req,before) ∧
      prepare (resolvedOps env) before req = some (.normal plan,ready) ∧
      Visits (resolvedOps env) plan ready 0 [] (.normal values,middle) plan.length ∧
      Ordered plan.key values result ∧ result.Perm values ∧
      ArrayRange.Steps (resolvedOps env).range middle (ArraySort.script plan result) (.normal (),t) ∧
      plan.length ≤ budget ∧ x = .object plan.target := by
  obtain ⟨req,before,_,requested,run,enough⟩ := ran
  obtain ⟨plan,ready,middle,values,result,setup,read,chosen,perm,writes,_,len,answer⟩ :=
    normal_result run
  exact ⟨req,before,plan,ready,middle,values,result,requested,setup,read,chosen,perm,writes,
    len ▸ enough,answer⟩

theorem normal_iff (env : Context) (h : Realm) (c : Call) (v : V) (t : Realm) :
    normal env h c = some (v,t) ↔ Invoked env h c (.normal v,t) := by
  rw [← call_iff,normal]
  cases reply : c.eval env h with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some pair =>
    obtain ⟨out,final⟩ := pair
    cases out with
    | normal => exact ⟨fun ok => (by cases ok; rfl),fun ok => (by cases ok; rfl)⟩
    | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

end JsProof.Test262.SortScripts



/-! Whole-file judgments. Every argument, assignment and assertion has
a derivation, including both sides of comparisons and the throw path. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SortScripts
open Objects Values

def Computes (env : Context) (h : Realm) (expr : Expr) (v : V) (t : Realm) : Prop :=
  match expr with
  | .invoke c => Invoked env h c (.normal v,t)
  | .instanceOf c kind =>
    ∃ result flag, Invoked env h c (.normal result,t) ∧ kind.test t result = some flag ∧
      v = ArrayCallback.boolean flag
  | other => other.eval env h = some (v,t)

theorem expr_iff (env : Context) (h : Realm) (e : Expr) (v : V) (t : Realm) :
    e.eval env h = some (v,t) ↔ Computes env h e v t := by
  cases e with
  | input | own | member | frozen => rfl
  | invoke => exact normal_iff _ _ _ _ _
  | instanceOf c kind =>
    rw [Expr.eval,Computes]
    constructor
    · intro ok
      obtain ⟨⟨result,u⟩,reply,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨flag,yes,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨result,flag,(normal_iff _ _ _ _ _).mp reply,yes,rfl⟩
    · rintro ⟨result,flag,reply,yes,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,(normal_iff _ _ _ _ _).mpr reply,
        Assign.bind_some_iff.mpr ⟨flag,yes,rfl⟩⟩

def Compared (env : Context) (h : Realm) (a b : Expr) (predicate : V → V → Bool) (after : Realm) : Prop :=
  ∃ x y next, Computes env h a x next ∧ Computes env next b y after ∧ predicate x y = true

theorem compare_iff (env : Context) (h : Realm) (a b : Expr) (predicate : V → V → Bool) (after : Realm) :
    compare env h a b predicate = some after ↔ Compared env h a b predicate after := by
  constructor
  · intro ok
    obtain ⟨⟨x,next⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨y,final⟩,right,test⟩ := Assign.bind_some_iff.mp rest
    dsimp only at test
    split at test
    · next yes =>
      cases test
      exact ⟨x,y,next,(expr_iff _ _ _ _ _).mp left,(expr_iff _ _ _ _ _).mp right,yes⟩
    · cases test
  · rintro ⟨x,y,next,left,right,same⟩
    refine Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _).mpr left,
      Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _).mpr right,?_⟩⟩
    exact ite_eq_left same

def Observed (env : Context) (h : Realm) (a b : Expr) (final : Realm) : Prop :=
  ∃ i j t u, Computes env h a (.object i) t ∧ Computes env t b (.object j) u ∧
    RangeScripts.Compare.Compared u i j budget final

theorem observe_iff (env : Context) (h : Realm) (a b : Expr) (final : Realm) :
    observe env h a b = some final ↔ Observed env h a b final := by
  constructor
  · intro ok
    obtain ⟨⟨x,t⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
    cases x with
    | primitive | symbol => cases rest
    | object i =>
      obtain ⟨⟨y,u⟩,right,done⟩ := Assign.bind_some_iff.mp rest
      cases y with
      | primitive | symbol => cases done
      | object j => exact ⟨i,j,t,u,(expr_iff _ _ _ _ _).mp left,(expr_iff _ _ _ _ _).mp right,
          RangeScripts.Compare.check_iff.mp done⟩
  · rintro ⟨i,j,t,u,left,right,done⟩
    exact Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _).mpr left,
      Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _).mpr right,RangeScripts.Compare.check_iff.mpr done⟩⟩

def Evaluates (env : Context) (h : Realm) (s : Statement) (final : Realm) : Prop :=
  match s with
  | .bind fresh id e =>
    fresh.allowed h id = true ∧
    ∃ v t, Computes env h e v t ∧ SearchEffects.bindName t id v = final
  | .same neg a b => Compared env h a b (ArrayScripts.same neg) final
  | .matches a b => Observed env h a b final
  | .strict a b => Compared env h a b ArrayScripts.strict final
  | .truth e => Computes env h e (.primitive (.flag true)) final
  | .skip c => ∃ x, Invoked env h c (.normal x,final)
  | .throws expected c =>
    ∃ result, Invoked env h c (result,final) ∧ SearchEffects.matchesError final expected result = true
  | other => ordinaryStep env h other = some final

theorem ordinary_iff (env : Context) (h : Realm) (s : Statement) (final : Realm) :
    ordinaryStep env h s = some final ↔ Evaluates env h s final := by
  cases s with
  | borrow | comparator | remove | accessor | write => rfl
  | «matches» => exact observe_iff _ _ _ _ _
  | same | strict => exact compare_iff _ _ _ _ _ _
  | truth e =>
    rw [ordinaryStep,Evaluates,← expr_iff]
    constructor
    · intro ok
      obtain ⟨⟨v,t⟩,hit,ok⟩ := Assign.bind_some_iff.mp ok
      cases v with
      | primitive d =>
        cases d with
        | flag b =>
          cases b with
          | true => cases ok; exact hit
          | false => cases ok
        | _ => cases ok
      | _ => cases ok
    · intro hit
      rw [hit]
      rfl
  | skip c =>
    rw [ordinaryStep,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨x,t⟩,hit,rfl⟩ := Assign.map_some ok
      exact ⟨x,(normal_iff _ _ _ _ _).mp hit⟩
    · rintro ⟨x,ok⟩
      rw [(normal_iff _ _ _ _ _).mpr ok]
      rfl
  | throws e c =>
    rw [ordinaryStep,Evaluates]
    constructor
    · intro ok
      obtain ⟨⟨result,t⟩,hit,test⟩ := Assign.bind_some_iff.mp ok
      dsimp only at test
      split at test
      · next yes =>
        cases test
        exact ⟨result,(call_iff _ _ _ _).mp hit,yes⟩
      · cases test
    · rintro ⟨result,ran,yes⟩
      refine Assign.bind_some_iff.mpr ⟨_,(call_iff _ _ _ _).mpr ran,?_⟩
      exact ite_eq_left yes
  | bind fresh id expr =>
    rw [ordinaryStep,Evaluates]
    cases ok : fresh.allowed h id with
    | false => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
    | true =>
      constructor
      · intro step
        obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp step
        obtain ⟨⟨v,t⟩,ev,last⟩ := Assign.bind_some_iff.mp rest
        exact ⟨rfl,v,t,(expr_iff _ _ _ _ _).mp ev,Option.some.inj last⟩
      · rintro ⟨_,v,t,ev,rfl⟩
        rw [← expr_iff] at ev
        rw [ev]
        rfl

def Performs (w : World) (s : Statement) (final : World) : Prop :=
  match s with
  | .accessor base k hook => bindHook w base k hook = some final
  | .comparator id d => bindComparator w id d = some final
  | s => ∃ t, Evaluates w.table w.heap s t ∧ final = ⟨w.table,t⟩

private theorem ordinary_step (w : World) (s : Statement) (final : World) :
    (ordinaryStep w.table w.heap s).map (fun h => World.mk w.table h) = some final ↔
      ∃ t, Evaluates w.table w.heap s t ∧ final = ⟨w.table,t⟩ := by
  constructor
  · intro ok
    obtain ⟨t,step,rfl⟩ := Assign.map_some ok
    exact ⟨t,(ordinary_iff _ _ _ _).mp step,rfl⟩
  · rintro ⟨t,ran,rfl⟩
    rw [(ordinary_iff _ _ _ _).mpr ran]; rfl

theorem step_iff (h : World) (s : Statement) (final : World) :
    step h s = some final ↔ Performs h s final := by
  cases s with
  | accessor | comparator => rfl
  | bind a b c => exact ordinary_step h (.bind a b c) final
  | write a b c => exact ordinary_step h (.write a b c) final
  | remove a b => exact ordinary_step h (.remove a b) final
  | borrow a b => exact ordinary_step h (.borrow a b) final
  | skip a => exact ordinary_step h (.skip a) final
  | strict a b => exact ordinary_step h (.strict a b) final
  | same a b c => exact ordinary_step h (.same a b c) final
  | «matches» a b => exact ordinary_step h (.matches a b) final
  | truth a => exact ordinary_step h (.truth a) final
  | throws a b => exact ordinary_step h (.throws a b) final

inductive Sequence : World → List Statement → World → Prop where
  | done : Sequence h [] h
  | next : Performs h s next → Sequence next tail final → Sequence h (s :: tail) final

theorem execute_iff (h : World) (ss : List Statement) (after : World) :
    execute h ss = some after ↔ Sequence h ss after := by
  induction ss generalizing h with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨next,first,rest⟩
      exact .next ((step_iff _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {h final₁ final₂ : World} {ss : List Statement}
    (left : Sequence h ss final₁) (right : Sequence h ss final₂) : final₁ = final₂ :=
  Option.some.inj (((execute_iff _ _ _).mpr left).symm.trans ((execute_iff _ _ _).mpr right))

def Completes (withCompare : Bool) (ss : List Statement) : Prop :=
  admitted withCompare ss = true ∧ ∃ final, Sequence start ss final

theorem completes_iff {withCompare : Bool} (ss : List Statement) : check withCompare ss = true ↔ Completes withCompare ss := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨seen,ok⟩
    cases result : execute start ss with
    | none => rw [result] at ok; cases ok
    | some after => exact ⟨seen,_,(execute_iff _ _ _).mp result⟩
  · rintro ⟨seen,after,steps⟩
    rw [(execute_iff _ _ _).mpr steps]
    exact ⟨seen,rfl⟩

def Pass (withCompare strictMode : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (ArrayBlocks.lexCut a b) strictMode effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Completes withCompare ss

theorem pass_cut {withCompare : Bool} {src header body a b : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : ArrayBlocks.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check withCompare ss = true) (strictMode : Bool) :
    Pass withCompare strictMode (script strictMode src) :=
  ⟨a,b,ts,ss,lexedWith (ArrayBlocks.lexCut a b) bind comment tokens strictMode,
    parsed,nonempty,(completes_iff ss).mp ok⟩

theorem pass {withCompare : Bool} {src header body : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check withCompare ss = true) (strictMode : Bool) :
    Pass withCompare strictMode (script strictMode src) :=
  pass_cut (a := (ArrayScan.chunks body).1) (b := (ArrayScan.chunks body).2)
    bind comment tokens parsed nonempty ok strictMode

end JsProof.Test262.SortScripts
