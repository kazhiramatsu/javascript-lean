import JSiteTypedTree

/-!
Binding positions that differ from ordinary recursion through the AST.
The syntax rules for for-in and property names also have primitive
typing constructors, separate from the signature table.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem variableStatement : Produces "stat_var_decl" [.seq (.pair .t_string (.opt .t_expr))] .t_stat := by
  apply formed r968
  intro x pairs ok _
  exact .declare (bindings pairs ok)

theorem forVariable : Produces "stat_for_var"
    [.seq .t_label,.seq (.pair .t_string (.opt .t_expr)),.opt .t_expr,.opt .t_expr,.t_stat]
    .t_stat := by
  apply formed r930
  intro l labels hl x pairs hx a test ha b step hb t body ht _
  exact .forVar (bindings pairs hx) (scanTree rfl labels hl) (scanTree rfl pairs hx)
    (scanTree rfl test ha) (scanTree rfl step hb) (body ht)

theorem switchStatement : Produces "stat_switch" [.seq .t_label,.t_expr,.t_switchbody] .t_stat := by
  apply formed r938
  intro l labels hl e expr he b body hb _
  obtain ⟨ls',rfl⟩ := labels.1 rfl hl
  exact .switch (fun x mem => labels.2 x mem (children (goodArgs hl) mem)) (expr he) (body hb)

theorem forInStatement {l a b t : T} (labels : Stable (.seq .t_label) l)
    (first : Stable .t_expr a) (second : Stable .t_expr b) (body : Stable .t_stat t) :
    Stable .t_stat (.node "stat_for_in" [l,a,b,t]) := by
  intro ok
  have all : Many [.seq .t_label,.t_expr,.t_expr,.t_stat] [l,a,b,t] :=
    .cons labels (.cons first (.cons second (.cons body .nil)))
  exact .plain rfl (all.scanned rfl (goodArgs ok))

theorem forInVariable {l x a e t : T} (labels : Stable (.seq .t_label) l)
    (name : Stable .t_string x) (init : Stable (.opt .t_expr) a) (input : Stable .t_expr e)
    (body : Stable .t_stat t) : Stable .t_stat (.node "stat_for_in_var" [l,x,a,e,t]) := by
  intro ok
  have ready := goodArgs ok
  have tail := Site.rest (Site.rest ready)
  exact .forIn (name (Site.first (Site.rest ready))) (scanTree rfl labels (Site.first ready))
    (scanTree rfl init (Site.first tail)) (input (Site.first (Site.rest tail)))
    (body (Site.first (Site.rest (Site.rest tail))))

theorem textProperty {k : String} {x : T} (plain : Plain k = true) (name : Stable .t_string x) :
    Stable .t_propname (.node k [x]) := by
  intro ok
  obtain ⟨u,rfl⟩ := name (Site.first (goodArgs ok))
  exact ⟨Scanned.single plain (.value _),.text u,rfl⟩

theorem numericProperty {x : T} (number : Stable .t_number x) :
    Stable .t_propname (.node "propname_number" [x]) := by
  intro ok
  obtain ⟨n,rfl⟩ := number (Site.first (goodArgs ok))
  exact ⟨Scanned.single rfl (.value _),.number n,rfl⟩

theorem literalNumber {x : T} (number : Stable .t_number x) :
    Stable .t_literal (.node "literal_number" [x]) := by
  intro ok
  obtain ⟨n,rfl⟩ := number (Site.first (goodArgs ok))
  exact .inr ⟨_,.number n,rfl,rfl⟩

end JsProof.JSCert.Typed.Stored
