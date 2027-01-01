import FlowOwnCheckDefine

/-!
Descriptor literal evaluation precedes descriptor conversion.
The initializer list allocates functions from left to right. Only
then are the six field names consulted in the standard order, with
the callability test reading the resulting closure table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnCheckComposition
open Objects OwnCheck
open IntrinsicPlans (Code Machine system Trace seq seq_iff trace_iff ensure ensure_iff)
open GeneratorMeta (V flag unpack)
open Flow (Runs)
variable {A B : Type} {sys : Machine OwnCheck.Context} {s t u : State}
  {i : ObjectId} {k : Key} {v x : V} {name : String} {a : A} {b : B}
  {q : Query} {c : Command} {p : OwnCheck.Program} {cs ds : List Command}

abbrev Entries := List (String × OwnCheck.Init)
variable {attrs : Entries} {env : ProxyCall.Env}

def definitions : Entries → Op ProxyCall.Env
  | [] => .done []
  | (name,init)::rest =>
    (create (fun s => init.eval s)).bind fun v =>
      (definitions rest).bind fun tail => fetch fun _ => ProxyCall.bind tail name v

theorem definitions_iff :
    Runs sys (definitions attrs) s env t ↔ initValues s attrs = some (env,t) := by
  induction attrs generalizing s env t with
  | nil => rw [definitions,Runs.done_iff,initValues,Option.some.injEq,Prod.mk.injEq]
  | cons item rest ih =>
    obtain ⟨name,init⟩ := item
    rw [definitions,allocated,Runs.bind_iff,initValues]
    cases pair : init.eval s with
    | mk value mid =>
      constructor
      · rintro ⟨_,_,initTail,bind⟩
        obtain ⟨seen,rfl⟩ := fetch_iff.mp bind
        have values := ih.mp initTail
        dsimp only at values ⊢
        rw [values]
        change ((ProxyCall.bind _ name value).bind _) = _
        rw [seen]
        rfl
      · intro ok
        obtain ⟨⟨_,_⟩,values,more⟩ := unpack ok
        obtain ⟨_,seen,done⟩ := unpack more
        cases done
        exact ⟨_,_,ih.mpr values,fetch_iff.mpr ⟨seen,rfl⟩⟩

def descriptor (name : String) (k : Key) (attrs : Entries) : Op Unit :=
  (fetch (fun s => lookupId s name)).bind fun i =>
    (definitions attrs).bind fun env =>
      (fetch (fun t => readFields t env {} Objects.Properties.order)).bind fun d =>
        install i k d

theorem descriptor_iff :
    Runs sys (descriptor name k attrs) s () t ↔ OwnCheck.install s name k attrs = some t := by
  rw [descriptor,fetched,OwnCheck.install]
  constructor
  · rintro ⟨_,hit,more⟩
    obtain ⟨env,mid,literal,rest⟩ := Runs.bind_iff.mp more
    obtain ⟨d,converted,last⟩ := fetched.mp rest
    rw [hit,definitions_iff.mp literal]
    change ((readFields mid env {} Objects.Properties.order).bind _) = _
    rw [converted]
    exact install_iff.mp last
  · intro ok
    obtain ⟨_,hit,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,literal,rest⟩ := unpack more
    obtain ⟨_,converted,last⟩ := unpack rest
    exact ⟨_,hit,Runs.bind_iff.mpr
      ⟨_,_,definitions_iff.mpr literal,fetched.mpr ⟨_,converted,install_iff.mpr last⟩⟩⟩

theorem descriptor_applied (ran : Trace (descriptor name k attrs) s () t) :
    ∃ i env mid d o after, lookupId s name = some i ∧ initValues s attrs = some (env,mid) ∧
      readFields mid env {} Objects.Properties.order = some d ∧
      ordinary mid i = some o ∧ Objects.Properties.Applied o k d after ∧
      t = mid.setNode i after := by
  obtain ⟨i,seen,more⟩ := fetched.mp (trace_iff.mp ran)
  obtain ⟨env,mid,literal,rest⟩ := Runs.bind_iff.mp more
  obtain ⟨d,converted,last⟩ := fetched.mp rest
  obtain ⟨o,after,applied⟩ := installed (trace_iff.mpr last)
  exact ⟨i,env,mid,d,o,after,seen,definitions_iff.mp literal,converted,applied⟩

end JsProof.Test262.OwnCheckComposition
