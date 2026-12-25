import PEqualBQP.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
namespace PEqualBQP.Outside.L_child_ad877370a4bd4825df738ab81f154dcc84ece9426823c2daa8bbc5c3169f164e
open PEqualBQP.UniformLanguages
open Turing
open ListBlank (append flatMap nth_mk cons_mk append_mk cons_flatMap flatMap_mk append_assoc head_mk tail_mk head_cons tail_cons map_mk)
open Option (bind_some map_some map_eq_some_iff)
open List (length_append length_cons length_replicate length_singleton)
section CoreHelpers
abbrev OB:=Option Bool
lemma itS {α:Type*} (f : α->α) n x:f^[n+1] x=f^[n] (f x):=Function.iterate_succ_apply f n x
lemma itA {α:Type*} (f : α->α) m n x:f^[m+n] x=f^[m] (f^[n] x):=Function.iterate_add_apply f m n x
lemma ltS (n:ℕ):n<n+1:=Nat.lt_succ_self n
lemma ltL {m n:ℕ} (h:m<=n):m<n+1:=Nat.lt_succ_of_le h
lemma laA {α} (a b c:List α):a ++ b ++ c=a ++ (b ++ c):=List.append_assoc a b c
lemma fldL (m:ℕ):(field m).length=m+1:=by simp [field]
abbrev tick {G Q:Type*} [Inhabited G] [Inhabited Q] (M:TM0.Machine G Q)
    (v:Option (TM0.Cfg G Q)):Option (TM0.Cfg G Q):=v.bind (TM0.step M)
def Ri {G Q:Type*} [Inhabited G] [Inhabited Q] (M:TM0.Machine G Q)
    (c1 c2:TM0.Cfg G Q) (t:ℕ):Prop :=
  ∃ k ≤ t,(tick M)^[k] (some c1)=some c2
lemma Ri.r {G Q:Type*} [Inhabited G] [Inhabited Q] (M:TM0.Machine G Q)
    (c:TM0.Cfg G Q):Ri M c c 0:=⟨0,le_rfl,rfl⟩
lemma Ri.s {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q}
    {c1 c2:TM0.Cfg G Q} (h:TM0.step M c1=some c2):Ri M c1 c2 1 :=
  ⟨1,le_rfl,by simpa [tick] using h⟩
lemma Ri.t {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q}
    {c1 c2 c3:TM0.Cfg G Q} {t1 t2:ℕ}
    (h1:Ri M c1 c2 t1) (h2:Ri M c2 c3 t2) :
    Ri M c1 c3 (t1+t2):=by
  rcases h1 with ⟨k1,hk1,he1⟩;rcases h2 with ⟨k2,hk2,he2⟩
  exact ⟨k2+k1,by omega,by rw [itA,he1,he2]⟩
lemma Ri.m {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q}
    {c1 c2:TM0.Cfg G Q} {t1 t2:ℕ}
    (h:Ri M c1 c2 t1) (hle:t1<=t2):Ri M c1 c2 t2:=by
  rcases h with ⟨k,hk,he⟩;exact ⟨k,le_trans hk hle,he⟩
lemma Ri.st {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q}
    {c1 c2 c3:TM0.Cfg G Q} {t:ℕ}
    (h:TM0.step M c1=some c2) (r:Ri M c2 c3 t):Ri M c1 c3 (1+t) :=
  (Ri.s h).t r
lemma rstep {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q}
    {c1 c3:TM0.Cfg G Q} {t:ℕ} (ht:0<t)
    (h:∀ M₀,M₀ = M->match TM0.step M c1 with | none=>False | some c2=>Ri M₀ c2 c3 (t - 1)) :
    Ri M c1 c3 t:=by
  have h':=h M rfl
  cases hs:TM0.step M c1 with
  | none=>rw [hs] at h';exact False.elim h'
  | some c2=>rw [hs] at h';exact ((Ri.s hs).t h').m (by omega)
lemma rtrans {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q}
    {c1 c2 c3:TM0.Cfg G Q} {t1 t:ℕ} (ht:t1<=t)
    (h1:Ri M c1 c2 t1) (h2:Ri M c2 c3 (t - t1)) :
    Ri M c1 c3 t :=
  (h1.t h2).m (by omega)
lemma rToOut {s:ℕ} {M:Machine s} {inp out:Word}
    {z:TM0.Cfg (OB) (Fin (s+1))} {t:ℕ}
    (hr:Ri M (TM0.init (inp.map some)) z t)
    (hhalt:TM0.step M z=none) (hout:z.Tape.right₀ = ListBlank.mk (out.map some)) :
    OutputsWithin M inp out t:=by
  rcases hr with ⟨k,hk,he⟩;exact ⟨z,⟨⟨⟨k,he⟩,hk⟩⟩,hhalt,hout⟩
lemma lb_app_s {G:Type*} [Inhabited G] (xs:List G) (a:G)
    (R:ListBlank G):append (xs ++ [a]) R=append xs (R.cons a):=by
  induction xs with | nil=>rfl | cons x xs ih=>simp [append,ih]
lemma lb_mk_def {G:Type*} [Inhabited G] (xs:List G) :
    ListBlank.mk (xs ++ [default])=ListBlank.mk xs :=
  (Quotient.sound' (Or.inl ⟨1,rfl⟩)).symm
lemma lb_cons_def {G:Type*} [Inhabited G] :
    ListBlank.cons (default:G) (ListBlank.mk [])=ListBlank.mk [] :=
  (Quotient.sound' (Or.inl ⟨1,rfl⟩)).symm
@[simp] lemma opt_def:(default:OB)=none:=rfl
@[simp] lemma lb_mk_none :
    ListBlank.mk [(none:OB)]=ListBlank.mk []:=lb_cons_def
@[simp] lemma lb_cons_none :
    ListBlank.cons (none:OB) (ListBlank.mk [])=ListBlank.mk []:=lb_cons_def
lemma scR {G Q:Type*} [Inhabited G] [Inhabited Q]
    (M:TM0.Machine G Q) (q:Q) (p:G->Bool)
    (hstep:∀ a,p a=true->M q a=some (q,.move .right)) :
    ∀ (ys:List G),(∀ y ∈ ys,p y=true)->∀ (L R:ListBlank G),
      (tick M)^[ys.length] (some ⟨q,Tape.mk' L (append ys R)⟩) =
        some ⟨q,Tape.mk' (append ys.reverse L) R⟩ := by
  intro ys;induction ys with
  | nil=>intro _ L R;rfl
  | cons y ys ih =>
    intro hy L R
    have h1:tick M (some ⟨q,Tape.mk' L (append (y :: ys) R)⟩) =
        some ⟨q,Tape.mk' (L.cons y) (append ys R)⟩ := by
      simp [tick,TM0.step,append,hstep y (hy y List.mem_cons_self)]
    rw [length_cons,itS,h1]
    simpa [List.reverse_cons,lb_app_s] using
      ih (fun x hx=>hy x (List.mem_cons_of_mem _ hx)) (L.cons y) R
lemma scL {G Q:Type*} [Inhabited G] [Inhabited Q]
    (M:TM0.Machine G Q) (q:Q) (p:G->Bool)
    (hstep:∀ a,p a=true->M q a=some (q,.move .left)) :
    ∀ (ys:List G),(∀ y ∈ ys,p y=true)->∀ (L R:ListBlank G),
      (tick M)^[ys.length] (some ⟨q,(Tape.mk' (append ys.reverse L) R).move .left⟩) =
        some ⟨q,(Tape.mk' L (append ys R)).move .left⟩ := by
  intro ys;refine List.reverseRecOn ys (fun _ _ _=>rfl) ?_
  intro ys' y ih hy L R
  have h1:(Tape.mk' (append (ys' ++ [y]).reverse L) R).move .left =
      Tape.mk' (append ys'.reverse L) (R.cons y):=by
    simp [List.reverse_append,append]
  have hs1:tick M (some ⟨q,Tape.mk' (append ys'.reverse L) (R.cons y)⟩) =
      some ⟨q,(Tape.mk' (append ys'.reverse L) (R.cons y)).move .left⟩ := by
    simp [tick,TM0.step,hstep y (hy y (by simp))]
  rw [length_append,length_singleton,itS,h1,hs1]
  simpa [lb_app_s] using
    ih (fun x hx=>hy x (by simp [hx])) L (R.cons y)
lemma tk_none {G Q:Type*} [Inhabited G] [Inhabited Q] (M:TM0.Machine G Q) :
    ∀ n,(tick M)^[n] none=none
  | 0=>rfl
  | n+1=>by rw [itS];exact tk_none M n
lemma relabel_pt {ι : Type} {inp out : ι->Word}
    {Q:Type} [Fintype Q] [Inhabited Q]
    (M:TM0.Machine (OB) Q) (c k:ℕ)
    (h:∀ i,∃ z,Ri M (TM0.init ((inp i).map some)) z (c*((inp i).length+1) ^ k) /\
      TM0.step M z=none/\z.Tape.right₀ = ListBlank.mk ((out i).map some)) :
    PolyTransduces inp out:=by
  classical
  have hpos:0<Fintype.card Q:=Fintype.card_pos
  let s:=Fintype.card Q - 1
  let e₀ : Q ≃ Fin (s+1):=Fintype.equivFinOfCardEq (by omega)
  let e:Q ≃ Fin (s+1):=e₀.trans (Equiv.swap (e₀ default) 0)
  have he0:e default=0:=by simp [e]
  let M':Machine s:=fun q a=>(M (e.symm q) a).map (Prod.map e id)
  have hstep_map:∀ c1:TM0.Cfg (OB) Q,
      TM0.step M' ⟨e c1.q,c1.Tape⟩ = (TM0.step M c1).map (fun c2=>⟨e c2.q,c2.Tape⟩):=by
    intro ⟨q,T⟩;simp only [TM0.step,M',Equiv.symm_apply_apply]
    cases M q T.head with
    | none=>rfl
    | some qa=>rcases qa with ⟨q',act⟩;cases act <;> rfl
  have hiter_map:∀ m (c1 c2:TM0.Cfg (OB) Q),
      (tick M)^[m] (some c1)=some c2 ->
      (tick M')^[m] (some ⟨e c1.q,c1.Tape⟩)=some ⟨e c2.q,c2.Tape⟩ := by
    intro m;induction m with
    | zero=>intro c1 c2 hm;simp only [Function.iterate_zero_apply,Option.some.injEq] at hm ⊢;subst hm;rfl
    | succ m ih =>
      intro c1 c2 hm;rw [itS] at hm ⊢
      cases hs:TM0.step M c1 with
      | none=>simp only [tick,bind_some,hs] at hm;rw [tk_none] at hm;cases hm
      | some mid =>
        simp only [tick,bind_some,hs] at hm
        have hs':TM0.step M' ⟨e c1.q,c1.Tape⟩ = some ⟨e mid.q,mid.Tape⟩ := by rw [hstep_map,hs];rfl
        simp only [tick,bind_some,hs'];exact ih mid c2 hm
  refine ⟨s,M',c,k,fun i => ?_⟩
  rcases h i with ⟨z,⟨steps,hle,hev⟩,hhalt,hout⟩
  refine rToOut (z:=⟨e z.q,z.Tape⟩) ⟨steps,hle,?_⟩ (by rw [hstep_map,hhalt];rfl) hout
  let c₀ : TM0.Cfg (OB) Q:=TM0.init ((inp i).map some)
  have hinit:(⟨e c₀.q,c₀.Tape⟩ : TM0.Cfg (OB) (Fin (s+1)))=TM0.init ((inp i).map some):=by
    show (⟨e default,Tape.mk₁ ((inp i).map some)⟩ : TM0.Cfg (OB) (Fin (s+1))) =
      ⟨(0:Fin (s+1)),Tape.mk₁ ((inp i).map some)⟩
    rw [he0]
  rw [← hinit];exact hiter_map steps c₀ z hev
def RSup {G:Type*} [Inhabited G] (T:Tape G) (B:ℕ):Prop :=
  ∀ i:ℕ,B<=i->T.nth (i:ℤ)=default
lemma rs_init {G:Type*} [Inhabited G] (l:List G) :
    RSup (Tape.mk₁ l) l.length:=by
  intro i hi;rw [Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat];simp [nth_mk,List.getI_eq_default l hi]
lemma rs_step {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q}
    {c1 c2:TM0.Cfg G Q} {B:ℕ}
    (hs:TM0.step M c1=some c2) (hr:RSup c1.Tape B) :
    RSup c2.Tape (B+1):=by
  simp only [TM0.step,map_eq_some_iff] at hs
  rcases hs with ⟨⟨q',act⟩,_,rfl⟩;intro i hi
  cases act with
  | write a=>simp only [Tape.write_nth];rw [ite_eq_right (by omega:(i:ℤ)≠0)];exact hr i (by omega)
  | move d =>
    cases d with
    | right=>rw [Tape.move_right_nth,show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega];exact hr (i+1) (by omega)
    | left=>rw [Tape.move_left_nth,show (i:ℤ) - 1=((i - 1:ℕ):ℤ) by omega];exact hr (i - 1) (by omega)
lemma rs_iter {G Q:Type*} [Inhabited G] [Inhabited Q] {M:TM0.Machine G Q} :
    ∀ (k:ℕ) {c1 c2:TM0.Cfg G Q} {B:ℕ},
      (tick M)^[k] (some c1)=some c2->RSup c1.Tape B->RSup c2.Tape (B+k)
  | 0,_,_,_,he,hr=>by simp only [Function.iterate_zero_apply,Option.some.injEq] at he;subst he;simpa using hr
  | k+1,c1,c2,B,he,hr=>by
    rw [itS] at he
    cases hs:TM0.step M c1 with
    | none=>simp only [tick,bind_some,hs] at he;rw [tk_none] at he;cases he
    | some mid =>
      simp only [tick,bind_some,hs] at he
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rs_iter k he (rs_step hs hr)
lemma out_len_le {s:ℕ} {M:Machine s} {inp out:Word} {t:ℕ}
    (h:OutputsWithin M inp out t):out.length<=inp.length+t:=by
  rcases h with ⟨z,⟨⟨⟨k,he⟩,hle⟩⟩,_,hout⟩;dsimp only at hle
  have hr:=rs_iter k he (rs_init (inp.map some));rw [List.length_map] at hr
  by_contra hlt;have hlt':inp.length+t<out.length:=Nat.lt_of_not_ge hlt
  have h1:z.Tape.nth ((inp.length+k:ℕ):ℤ)=none:=hr (inp.length+k) le_rfl
  have h2:=congrArg (fun lb=>lb.nth (inp.length+k)) hout
  rw [Tape.right₀_nth,h1,nth_mk,List.getI_eq_getElem _ (by simp;omega)] at h2;simp at h2
end CoreHelpers
section BlockCompiler
structure ASpec (G:Type) [Fintype G] [Inhabited G] [DecidableEq G] where
  embed:Bool->G
  embed_ne_default:∀ b,embed b≠default
  embed_ne:embed false≠embed true
variable {G Q : Type} [Fintype G] [Inhabited G] [DecidableEq G] [Inhabited Q]
abbrev bS (G:Type) [Fintype G]:ℕ := Fintype.card G
lemma bS_pos (G:Type) [Fintype G] [Inhabited G]:0<bS G:=Fintype.card_pos
noncomputable def eV (g:G):Fin (bS G)->OB :=
  if g=default then fun _=>none else fun j=>some (decide (j=Fintype.equivFin G g))
lemma eV_def:eV (G:=G) default=fun _=>none:=by simp [eV]
lemma eV_some {g:G} (hg:g≠default) (j:Fin (bS G)) :
    (eV g j).isSome=true:=by simp [eV,hg]
lemma eV_inj:Function.Injective (eV (G:=G)):=by
  intro g1 g2 h
  by_cases h1:g1=default <;> by_cases h2:g2=default
  · rw [h1,h2]
  · exfalso;have h0:=congrFun h ⟨0,bS_pos G⟩;simp [eV,h1,h2] at h0
  · exfalso;have h0:=congrFun h ⟨0,bS_pos G⟩;simp [eV,h1,h2] at h0
  · have hj:=congrFun h (Fintype.equivFin G g1)
    simp only [eV,h1,h2,↓reduceIte,Option.some.injEq] at hj
    exact (Fintype.equivFin G).injective (of_decide_eq_true hj.symm)
noncomputable def dV:(Fin (bS G)->OB)->G:=Function.invFun (eV (G:=G))
lemma dV_eV (g:G):dV (eV g)=g:=Function.leftInverse_invFun eV_inj g
noncomputable def eL (g:G):List (OB):=List.ofFn (eV g)
lemma eL_len (g:G):(eL g).length=bS G:=by simp [eL]
lemma eL_def:eL (G:=G) default=List.replicate (bS G) none:=by
  apply List.ext_getElem <;> simp [eL,eV_def]
lemma eL_def_ex:∃ n,eL (G:=G) default=List.replicate n (default:OB) :=
  ⟨bS G,eL_def⟩
lemma eL_rdef_ex:∃ n,(eL (G:=G) default).reverse=List.replicate n (default:OB) :=
  ⟨bS G,by rw [eL_def,List.reverse_replicate];rfl⟩
lemma eL_some {g:G} (hg:g≠default):∀ x ∈ eL g,x.isSome=true:=by
  intro x hx;simp only [eL,List.mem_ofFn] at hx;rcases hx with ⟨j,rfl⟩;exact eV_some hg j
noncomputable def tT' (L R:ListBlank G):Tape (OB) :=
  Tape.mk' (L.flatMap (fun g=>(eL g).reverse) eL_rdef_ex)
    (R.flatMap eL eL_def_ex)
noncomputable def tT (T:Tape G):Tape (OB):=tT' T.left T.right₀
lemma tT_mk' (L R:ListBlank G):tT (Tape.mk' L R)=tT' L R:=by simp [tT]
lemma tT'_ml (L R:ListBlank G) :
    (Tape.move Dir.left)^[bS G] (tT' L R)=tT' L.tail (R.cons L.head):=by
  obtain ⟨a,L,rfl⟩ := L.exists_cons
  simp only [tT',cons_flatMap,head_cons,tail_cons]
  suffices ∀ {L' R':ListBlank (OB)} {l1 l2:List (OB)},
      eL a=List.reverseAux l1 l2 ->
      (Tape.move Dir.left)^[l1.length] (Tape.mk' (append l1 L') (append l2 R')) =
        Tape.mk' L' (append (eL a) R') by
    simpa [eL_len] using this (l1:=(eL a).reverse) (l2:=[]) (by simp)
  intro L' R' l1 l2 e;induction l1 generalizing l2 with
  | nil=>cases e;rfl
  | cons b l1 ih =>
    simp only [List.length,itS];convert ih e
    simp only [tail_cons,append,Tape.move_left_mk',head_cons]
lemma tT'_mr (L R:ListBlank G) :
    (Tape.move Dir.right)^[bS G] (tT' L R)=tT' (L.cons R.head) R.tail:=by
  suffices ∀ i (T:Tape (OB)),(Tape.move Dir.right)^[i] ((Tape.move Dir.left)^[i] T)=T by
    refine (Eq.symm ?_).trans (this (bS G) _)
    simp only [tT'_ml,ListBlank.cons_head_tail,head_cons,tail_cons]
  intro i T;induction i with | zero=>rfl | succ i ih =>
    rw [itS,Function.iterate_succ_apply',Tape.move_left_right,ih]
lemma tT_mv (T:Tape G) (d:Dir):(Tape.move d)^[bS G] (tT T)=tT (T.move d):=by
  obtain ⟨L,R,rfl⟩ := T.exists_mk';cases d <;> simp [tT_mk',tT'_ml,tT'_mr]
inductive CS (G Q:Type) [Fintype G] where
  | eLp | eAE (a:Bool) | eCL (a:Bool) | eSR (a:Bool)
  | eSA (il a:Bool) | eW (il a:Bool) (i:Fin (bS G))
  | eWM (il a:Bool) (i:Fin (bS G)) | eBI (il:Bool)
  | eBA (il:Bool) | eBRI | eBR
  | sR (q:Q) (i:Fin (bS G+1)) (v:Fin (bS G)->OB)
  | sRB (q:Q) (k:Fin (bS G+1)) (v:Fin (bS G)->OB)
  | sM (q:Q) (d:Dir) (k:Fin (bS G+1))
  | sW (q:Q) (g:G) (i:Fin (bS G))
  | sWM (q:Q) (g:G) (i:Fin (bS G))
  | sWB (q:Q) (k:Fin (bS G+1))
  | fB (ans:Bool) (k:Fin (bS G+1)) | halt
instance :Inhabited (CS G Q):=⟨.eLp⟩
@[simp] lemma cS_def {G Q:Type} [Fintype G]:(default:CS G Q)=.eLp:=rfl
noncomputable instance instFCS [Fintype Q]:Fintype (CS G Q):=by
  classical
  let b:=bS G;let V:=Fin b->OB
  haveI:Fintype Dir:=Fintype.ofEquiv Bool ⟨fun x=>if x then .right else .left,fun | .left=>false | .right=>true,fun x=>by cases x <;> rfl,fun d=>by cases d <;> rfl⟩
  let T:=Fin 19 × Option (Q ⊕ Bool) × Option (G ⊕ Dir ⊕ Bool) × Option (Fin b ⊕ Fin (b+1)) × Option V
  let n := @Option.none
  let toT:CS G Q->T
    | .eLp=>(0,n,n,n,n) | .eAE a=>(1,some (.inr a),n,n,n) | .eCL a=>(2,some (.inr a),n,n,n)
    | .eSR a=>(3,some (.inr a),n,n,n) | .eSA l a=>(4,some (.inr l),some (.inr (.inr a)),n,n)
    | .eW l a i=>(5,some (.inr l),some (.inr (.inr a)),some (.inl i),n) | .eWM l a i=>(6,some (.inr l),some (.inr (.inr a)),some (.inl i),n)
    | .eBI l=>(7,some (.inr l),n,n,n) | .eBA l=>(8,some (.inr l),n,n,n) | .eBRI=>(9,n,n,n,n) | .eBR=>(10,n,n,n,n)
    | .sR q i v=>(11,some (.inl q),n,some (.inr i),some v) | .sRB q k v=>(12,some (.inl q),n,some (.inr k),some v)
    | .sM q d k=>(13,some (.inl q),some (.inr (.inl d)),some (.inr k),n) | .sW q g i=>(14,some (.inl q),some (.inl g),some (.inl i),n)
    | .sWM q g i=>(15,some (.inl q),some (.inl g),some (.inl i),n) | .sWB q k=>(16,some (.inl q),n,some (.inr k),n)
    | .fB a k=>(17,some (.inr a),n,some (.inr k),n) | .halt=>(18,n,n,n,n)
  let fromT:T->Option (CS G Q)
    | (0,_,_,_,_)=>some .eLp | (1,some (.inr a),_,_,_)=>some (.eAE a) | (2,some (.inr a),_,_,_)=>some (.eCL a)
    | (3,some (.inr a),_,_,_)=>some (.eSR a) | (4,some (.inr l),some (.inr (.inr a)),_,_)=>some (.eSA l a)
    | (5,some (.inr l),some (.inr (.inr a)),some (.inl i),_)=>some (.eW l a i) | (6,some (.inr l),some (.inr (.inr a)),some (.inl i),_)=>some (.eWM l a i)
    | (7,some (.inr l),_,_,_)=>some (.eBI l) | (8,some (.inr l),_,_,_)=>some (.eBA l) | (9,_,_,_,_)=>some .eBRI | (10,_,_,_,_)=>some .eBR
    | (11,some (.inl q),_,some (.inr i),some v)=>some (.sR q i v) | (12,some (.inl q),_,some (.inr k),some v)=>some (.sRB q k v)
    | (13,some (.inl q),some (.inr (.inl d)),some (.inr k),_)=>some (.sM q d k) | (14,some (.inl q),some (.inl g),some (.inl i),_)=>some (.sW q g i)
    | (15,some (.inl q),some (.inl g),some (.inl i),_)=>some (.sWM q g i) | (16,some (.inl q),_,some (.inr k),_)=>some (.sWB q k)
    | (17,some (.inr a),_,some (.inr k),_)=>some (.fB a k) | (18,_,_,_,_)=>some .halt | _=>none
  have hl:∀ s:CS G Q,fromT (toT s)=some s:=fun s=>by cases s <;> rfl
  exact Fintype.ofInjective toT fun x y h=>Option.some.inj (by rw [← hl x,← hl y,h])
noncomputable def cM (sp:ASpec G) (M:TM0.Machine G Q) :
    TM0.Machine (OB) (CS G Q) :=
  let b:=bS G;let hb:0<b:=bS_pos G
  fun q a=>match q with
  | .eLp=>match a with
    | none=>some (.sR default 0 (fun _=>none),.write none)
    | some bit=>some (.eAE bit,.write none)
  | .eAE bit=>some (.eCL bit,.move .right)
  | .eCL bit=>match a with
    | some _=>some (.eSR bit,.move .right)
    | none=>some (.eSA true bit,.move .right)
  | .eSR bit=>match a with
    | some _=>some (.eSR bit,.move .right)
    | none=>some (.eSA false bit,.move .right)
  | .eSA il bit=>match a with
    | some _=>some (.eSA il bit,.move .right)
    | none=>some (.eW il bit ⟨0,hb⟩,.write none)
  | .eW il bit i=>some (.eWM il bit i,.write (eV (sp.embed bit) i))
  | .eWM il bit i =>
    if h:i.val+1<b then some (.eW il bit ⟨i.val+1,h⟩,.move .right)
    else some (.eBI il,.move .right)
  | .eBI il=>some (.eBA il,.move .left)
  | .eBA il=>match a with
    | some _=>some (.eBA il,.move .left)
    | none=>if il then some (.sR default 0 (fun _=>none),.move .right)
              else some (.eBRI,.move .left)
  | .eBRI=>some (.eBR,.write a)
  | .eBR=>match a with
    | some _=>some (.eBR,.move .left)
    | none=>some (.eLp,.move .right)
  | .sR s i v =>
    if h:i.val<b then
      some (.sR s ⟨i.val+1,Nat.succ_lt_succ h⟩ (Function.update v ⟨i.val,h⟩ a),.move .right)
    else some (.sRB s ⟨b,ltS b⟩ v,.write a)
  | .sRB s k v=>match hk:k.val with
    | 0=>match M s (dV v) with
      | none=>some (.fB (decide (dV v=sp.embed true)) ⟨b,ltS b⟩,.write a)
      | some (s',.move d)=>some (.sM s' d ⟨b,ltS b⟩,.write a)
      | some (s',.write g')=>some (.sW s' g' ⟨0,hb⟩,.write a)
    | k'+1=>some (.sRB s ⟨k',by have :=k.isLt;omega⟩ v,.move .left)
  | .sM s d k=>match hk:k.val with
    | 0=>some (.sR s 0 (fun _=>none),.write a)
    | k'+1=>some (.sM s d ⟨k',by have :=k.isLt;omega⟩,.move d)
  | .sW s g i=>some (.sWM s g i,.write (eV g i))
  | .sWM s g i =>
    if h:i.val+1<b then some (.sW s g ⟨i.val+1,h⟩,.move .right)
    else some (.sWB s ⟨b,ltS b⟩,.move .right)
  | .sWB s k=>match hk:k.val with
    | 0=>some (.sR s 0 (fun _=>none),.write a)
    | k'+1=>some (.sWB s ⟨k',by have :=k.isLt;omega⟩,.move .left)
  | .fB ans k=>match hk:k.val with
    | 0=>some (.halt,.write (some ans))
    | k'+1=>some (.fB ans ⟨k',by have :=k.isLt;omega⟩,.move .right)
  | .halt=>none
variable {sp : ASpec G} {M : TM0.Machine G Q}
lemma sM_r (s:Q) (d:Dir) :
    ∀ k (hk:k<=bS G) (T:Tape (OB)),
      (tick (cM sp M))^[k+1] (some ⟨.sM s d ⟨k,ltL hk⟩,T⟩) =
        some ⟨.sR s 0 (fun _=>none),(Tape.move d)^[k] T⟩
  | 0,_,T=>by simp [tick,TM0.step,cM]
  | k+1,hk,T=>by
    rw [itS]
    have h1:tick (cM sp M) (some ⟨.sM s d ⟨k+1,ltL hk⟩,T⟩) =
        some ⟨.sM s d ⟨k,ltL (Nat.le_of_succ_le hk)⟩,T.move d⟩ := by
      simp [tick,TM0.step,cM]
    rw [h1,sM_r s d k (Nat.le_of_succ_le hk) (T.move d),← itS]
lemma sWB_r (s:Q) :
    ∀ k (hk:k<=bS G) (T:Tape (OB)),
      (tick (cM sp M))^[k+1] (some ⟨.sWB s ⟨k,ltL hk⟩,T⟩) =
        some ⟨.sR s 0 (fun _=>none),(Tape.move .left)^[k] T⟩
  | 0,_,T=>by simp [tick,TM0.step,cM]
  | k+1,hk,T=>by
    rw [itS]
    have h1:tick (cM sp M) (some ⟨.sWB s ⟨k+1,ltL hk⟩,T⟩) =
        some ⟨.sWB s ⟨k,ltL (Nat.le_of_succ_le hk)⟩,T.move .left⟩ := by
      simp [tick,TM0.step,cM]
    rw [h1,sWB_r s k (Nat.le_of_succ_le hk) (T.move .left),← itS]
lemma sRB_r (s:Q)
    (v:Fin (bS G)->OB) :
    ∀ k (hk:k<=bS G) (T:Tape (OB)),
      (tick (cM sp M))^[k] (some ⟨.sRB s ⟨k,ltL hk⟩ v,T⟩) =
        some ⟨.sRB s ⟨0,Nat.succ_pos _⟩ v,(Tape.move .left)^[k] T⟩
  | 0,_,_=>rfl
  | k+1,hk,T=>by
    rw [itS]
    have h1:tick (cM sp M) (some ⟨.sRB s ⟨k+1,ltL hk⟩ v,T⟩) =
        some ⟨.sRB s ⟨k,ltL (Nat.le_of_succ_le hk)⟩ v,T.move .left⟩ := by
      simp [tick,TM0.step,cM]
    rw [h1,sRB_r s v k (Nat.le_of_succ_le hk) (T.move .left),← itS]
lemma sR_r (s:Q) (L R:ListBlank G) :
    ∀ r (hr:r<=bS G) (v:Fin (bS G)->OB),
      (∀ j:Fin (bS G),j.val<bS G - r->v j=eV R.head j) ->
      (tick (cM sp M))^[r+1]
        (some ⟨.sR s ⟨bS G - r,by omega⟩ v,(Tape.move .right)^[bS G - r] (tT' L R)⟩) =
        some ⟨.sRB s ⟨bS G,ltS _⟩ (eV R.head),
          (Tape.move .right)^[bS G] (tT' L R)⟩
  | 0,_,v,hv=>by
    have :v=eV R.head:=funext fun j=>hv j (by omega);subst this
    simp only [Nat.sub_zero,Nat.zero_add,Function.iterate_one,tick,bind_some,TM0.step,
      cM,lt_self_iff_false,↓reduceDIte,map_some,Tape.write_self]
  | r+1,hr,v,hv=>by
    let i:=bS G - (r+1);have hi:i<bS G:=by omega
    have hi1:i+1=bS G - r:=by omega
    have hhead:((Tape.move .right)^[i] (tT' L R)).head=eV R.head ⟨i,hi⟩ := by
      rw [Tape.move_right_n_head];obtain ⟨a,R',rfl⟩ := R.exists_cons
      simp only [tT',Tape.mk'_nth_nat,cons_flatMap,head_cons]
      have hnth:(append (eL a) (R'.flatMap eL eL_def_ex)).nth i =
          (eL a)[i]'(by rw [eL_len];exact hi):=by
        induction R' using ListBlank.induction_on with | _ l =>
        simp only [flatMap_mk,append_mk,nth_mk]
        rw [List.getI_eq_getElem _ (by simp [eL_len];omega),List.getElem_append_left (by rw [eL_len];exact hi)]
      rw [hnth];simp [eL]
    rw [itS]
    have h1:tick (cM sp M)
        (some ⟨.sR s ⟨i,by omega⟩ v,(Tape.move .right)^[i] (tT' L R)⟩) =
        some ⟨.sR s ⟨i+1,Nat.succ_lt_succ hi⟩ (Function.update v ⟨i,hi⟩ (eV R.head ⟨i,hi⟩)),
          (Tape.move .right)^[i+1] (tT' L R)⟩ := by
      simp only [tick,bind_some,TM0.step,cM,hi,↓reduceDIte,hhead,map_some]
      congr 2;rw [Function.iterate_succ_apply']
    change (tick (cM sp M))^[r+1]
      (tick (cM sp M) (some ⟨.sR s ⟨i,by omega⟩ v,(Tape.move .right)^[i] (tT' L R)⟩))=_
    rw [h1]
    have hv':∀ j:Fin (bS G),j.val<bS G - r ->
        Function.update v ⟨i,hi⟩ (eV R.head ⟨i,hi⟩) j=eV R.head j:=by
      intro j hj;by_cases hji:j=⟨i,hi⟩
      · subst hji;simp
      · rw [Function.update_of_ne hji];exact hv j (by have :j.val≠i:=fun h=>hji (Fin.ext h);omega)
    simpa only [hi1] using sR_r s L R r (Nat.le_of_succ_le hr) _ hv'
lemma sW_r (s:Q) (g:G) :
    ∀ r (hr:0<r) (hrle:r<=bS G) (L' R':ListBlank (OB)) (l1 l2:List (OB)),
      l2.length=r ->
      (tick (cM sp M))^[2*r]
        (some ⟨.sW s g ⟨bS G - r,by omega⟩,Tape.mk' (append l1 L') (append l2 R')⟩) =
        some ⟨.sWB s ⟨bS G,ltS _⟩,
          Tape.mk' (append (List.reverseAux (List.ofFn (fun j:Fin r=>eV g ⟨bS G - r+j.val,by omega⟩)) l1) L') R'⟩
  | 0,h0,_,_,_,_,_,_=>by omega
  | r+1,_,hrle,L',R',l1,l2,hl2=>by
    rcases l2 with _ | ⟨x,l2'⟩;· simp at hl2
    simp only [length_cons,Nat.succ.injEq] at hl2
    let i:=bS G - (r+1);have hi:i<bS G:=by omega
    have hstep1:tick (cM sp M)
        (some ⟨.sW s g ⟨i,hi⟩,Tape.mk' (append l1 L') (append (x :: l2') R')⟩) =
        some ⟨.sWM s g ⟨i,hi⟩,Tape.mk' (append l1 L') (append (eV g ⟨i,hi⟩ :: l2') R')⟩ := by
      simp [tick,TM0.step,cM,append]
    cases r with
    | zero =>
      have hl2':=List.eq_nil_of_length_eq_zero hl2;subst hl2'
      have hnot : ¬ (i+1<bS G):=by omega
      have hstep2:tick (cM sp M)
          (some ⟨.sWM s g ⟨i,hi⟩,Tape.mk' (append l1 L') (append [eV g ⟨i,hi⟩] R')⟩) =
          some ⟨.sWB s ⟨bS G,ltS _⟩,Tape.mk' (append (eV g ⟨i,hi⟩ :: l1) L') R'⟩ := by
        simp [tick,TM0.step,cM,hnot,append]
      change (tick (cM sp M))^[2] _=_
      rw [itS,hstep1,Function.iterate_one,hstep2];simp [List.ofFn_succ,i]
    | succ r' =>
      have hlt:i+1<bS G:=by omega
      have hstep2:tick (cM sp M)
          (some ⟨.sWM s g ⟨i,hi⟩,Tape.mk' (append l1 L') (append (eV g ⟨i,hi⟩ :: l2') R')⟩) =
          some ⟨.sW s g ⟨i+1,hlt⟩,Tape.mk' (append (eV g ⟨i,hi⟩ :: l1) L') (append l2' R')⟩ := by
        simp [tick,TM0.step,cM,hlt,append]
      rw [show 2*(r'+1 + 1)=2*(r'+1)+1 + 1 by omega,
        itS,hstep1,itS,hstep2]
      rw [show (⟨i+1,hlt⟩ : Fin (bS G))=⟨bS G - (r'+1),by omega⟩ from Fin.ext (by dsimp only [i];omega),
        sW_r s g (r'+1) (Nat.succ_pos r') (by omega) L' R' (eV g ⟨i,hi⟩ :: l1) l2' hl2]
      congr 4;conv_rhs=>rw [List.ofFn_succ,List.reverseAux]
      congr 1;apply List.ofFn_inj.mpr;funext j;congr 1;apply Fin.ext;simp only [Fin.val_succ];omega
lemma sW_f (s:Q) (g:G) (T:Tape G) :
    (tick (cM sp M))^[3*bS G+1]
      (some ⟨.sW s g ⟨0,bS_pos G⟩,tT T⟩) =
      some ⟨.sR s 0 (fun _=>none),tT (T.write g)⟩ := by
  obtain ⟨L,R,rfl⟩ := T.exists_mk';obtain ⟨a,R',rfl⟩ := R.exists_cons
  have hb:=bS_pos G
  have hw:=sW_r (sp:=sp) (M:=M) s g (bS G) hb le_rfl
    (L.flatMap (fun x=>(eL x).reverse) eL_rdef_ex)
    (R'.flatMap eL eL_def_ex) [] (eL a) (eL_len a)
  have hof:List.ofFn (fun j:Fin (bS G)=>eV g ⟨bS G - bS G+j.val,by omega⟩)=eL g:=by
    apply List.ofFn_inj.mpr;funext j;congr 1;apply Fin.ext;simp
  rw [show 3*bS G+1=(bS G+1)+2*bS G by omega,itA]
  have htr:tT (Tape.mk' L (R'.cons a)) =
      Tape.mk' (append [] (L.flatMap (fun x=>(eL x).reverse) eL_rdef_ex))
        (append (eL a) (R'.flatMap eL eL_def_ex)):=by
    simp [tT,tT',cons_flatMap,append]
  rw [htr,show (⟨0,hb⟩ : Fin (bS G))=⟨bS G - bS G,by omega⟩ from Fin.ext (by simp),
    hw,hof,show (eL g).reverseAux []=(eL g).reverse from rfl]
  rw [show Tape.mk' (append (eL g).reverse (L.flatMap (fun x=>(eL x).reverse) eL_rdef_ex))
      (R'.flatMap eL eL_def_ex)=tT' (L.cons g) R' by simp [tT',cons_flatMap],
    sWB_r s (bS G) le_rfl,tT'_ml]
  simp [tT,Tape.write_mk']
lemma sR_rt (q:Q) (L R:ListBlank G) :
    Ri (cM sp M) ⟨.sR q 0 (fun _=>none),tT' L R⟩
      ⟨.sRB q ⟨0,Nat.succ_pos _⟩ (eV R.head),tT' L R⟩ (2*bS G+1):=by
  refine ⟨bS G+(bS G+1),by omega,?_⟩;rw [itA]
  have hr:=sR_r (sp:=sp) (M:=M) q L R (bS G) le_rfl (fun _=>none) (by intro j hj;omega)
  rw [show (0:Fin (bS G+1))=⟨bS G - bS G,by omega⟩ from Fin.ext (by simp),
    ← show (Tape.move .right)^[bS G - bS G] (tT' L R)=tT' L R by simp,
    hr,sRB_r q (eV R.head) (bS G) le_rfl,tT'_mr,tT'_ml]
  simp
lemma sim1 (c1 c2:TM0.Cfg G Q)
    (h:TM0.step M c1=some c2) :
    Ri (cM sp M) ⟨.sR c1.q 0 (fun _=>none),tT c1.Tape⟩
      ⟨.sR c2.q 0 (fun _=>none),tT c2.Tape⟩ (5*bS G+3):=by
  rcases c1 with ⟨q1,T1⟩;obtain ⟨L,R,rfl⟩ := T1.exists_mk'
  simp only [TM0.step,Tape.mk'_head,map_eq_some_iff] at h;rcases h with ⟨⟨q2,act⟩,hM,rfl⟩
  rw [tT_mk']
  refine rtrans (by omega) (sR_rt q1 L R) ?_
  cases act with
  | move d =>
    refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,dV_eV,hM,map_some,Tape.write_self];subst hM₀
    refine ⟨bS G+1,by omega,?_⟩
    rw [sM_r q2 d (bS G) le_rfl,← tT_mk',tT_mv]
  | write g' =>
    refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,dV_eV,hM,map_some,Tape.write_self];subst hM₀
    refine ⟨3*bS G+1,by omega,?_⟩
    rw [← tT_mk'];exact sW_f q2 g' _
lemma simI :
    ∀ k (c1 c2:TM0.Cfg G Q),(tick M)^[k] (some c1)=some c2 ->
      Ri (cM sp M) ⟨.sR c1.q 0 (fun _=>none),tT c1.Tape⟩
        ⟨.sR c2.q 0 (fun _=>none),tT c2.Tape⟩ (k*(5*bS G+3))
  | 0,c1,c2,he=>by simp only [Function.iterate_zero_apply,Option.some.injEq] at he;subst he;simpa using Ri.r _ _
  | k+1,c1,c2,he=>by
    rw [itS] at he
    cases hs:TM0.step M c1 with
    | none=>simp only [tick,bind_some,hs] at he;rw [tk_none] at he;cases he
    | some mid =>
      simp only [tick,bind_some,hs] at he
      exact ((sim1 c1 mid hs).t (simI k mid c2 he)).m (Nat.le_of_eq (by ring))
lemma simH (z:TM0.Cfg G Q)
    (hhalt:TM0.step M z=none) :
    Ri (cM sp M) ⟨.sR z.q 0 (fun _=>none),tT z.Tape⟩
      ⟨.fB (decide (z.Tape.head=sp.embed true)) ⟨bS G,ltS _⟩,tT z.Tape⟩
      (2*bS G+2):=by
  rcases z with ⟨q,T⟩;obtain ⟨L,R,rfl⟩ := T.exists_mk'
  simp only [TM0.step,Tape.mk'_head,Option.map_eq_none_iff] at hhalt;rw [tT_mk']
  refine rtrans (by omega) (sR_rt q L R) ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,dV_eV,hhalt,map_some,Tape.write_self];subst hM₀
  exact (Ri.r _ _).m (by omega)
lemma eW_r (il a:Bool) :
    ∀ r (hr:0<r) (hrle:r<=bS G) (L':ListBlank (OB)) (l1:List (OB)),
      (tick (cM sp M))^[2*r]
        (some ⟨.eW il a ⟨bS G - r,by omega⟩,Tape.mk' (append l1 L') (ListBlank.mk [])⟩) =
        some ⟨.eBI il,
          Tape.mk' (append (List.reverseAux (List.ofFn (fun j:Fin r=>eV (sp.embed a) ⟨bS G - r+j.val,by omega⟩)) l1) L') (ListBlank.mk [])⟩
  | 0,h0,_,_,_=>by omega
  | r+1,_,hrle,L',l1=>by
    let i:=bS G - (r+1);have hi:i<bS G:=by omega
    have hstep1:tick (cM sp M)
        (some ⟨.eW il a ⟨i,hi⟩,Tape.mk' (append l1 L') (ListBlank.mk [])⟩) =
        some ⟨.eWM il a ⟨i,hi⟩,Tape.mk' (append l1 L') (ListBlank.mk [eV (sp.embed a) ⟨i,hi⟩])⟩ := by
      simp [tick,TM0.step,cM]
    cases r with
    | zero =>
      have hnot : ¬ (i+1<bS G):=by omega
      have hstep2:tick (cM sp M)
          (some ⟨.eWM il a ⟨i,hi⟩,Tape.mk' (append l1 L') (ListBlank.mk [eV (sp.embed a) ⟨i,hi⟩])⟩) =
          some ⟨.eBI il,Tape.mk' (append (eV (sp.embed a) ⟨i,hi⟩ :: l1) L') (ListBlank.mk [])⟩ := by
        simp [tick,TM0.step,cM,hnot,append]
      change (tick (cM sp M))^[2] _=_
      rw [itS,hstep1,Function.iterate_one,hstep2];simp [List.ofFn_succ,i]
    | succ r' =>
      have hlt:i+1<bS G:=by omega
      have hstep2:tick (cM sp M)
          (some ⟨.eWM il a ⟨i,hi⟩,Tape.mk' (append l1 L') (ListBlank.mk [eV (sp.embed a) ⟨i,hi⟩])⟩) =
          some ⟨.eW il a ⟨i+1,hlt⟩,Tape.mk' (append (eV (sp.embed a) ⟨i,hi⟩ :: l1) L') (ListBlank.mk [])⟩ := by
        simp [tick,TM0.step,cM,hlt,append]
      rw [show 2*(r'+1 + 1)=2*(r'+1)+1 + 1 by omega,
        itS,hstep1,itS,hstep2]
      rw [show (⟨i+1,hlt⟩ : Fin (bS G))=⟨bS G - (r'+1),by omega⟩ from Fin.ext (by dsimp only [i];omega),
        eW_r il a (r'+1) (Nat.succ_pos r') (by omega) L' (eV (sp.embed a) ⟨i,hi⟩ :: l1)]
      congr 4;conv_rhs=>rw [List.ofFn_succ,List.reverseAux]
      congr 1;apply List.ofFn_inj.mpr;funext j;congr 1;apply Fin.ext;simp only [Fin.val_succ];omega
lemma eW_f (il a:Bool) (L':ListBlank (OB)) :
    (tick (cM sp M))^[2*bS G]
      (some ⟨.eW il a ⟨0,bS_pos G⟩,Tape.mk' L' (ListBlank.mk [])⟩) =
      some ⟨.eBI il,Tape.mk' (append (eL (sp.embed a)).reverse L') (ListBlank.mk [])⟩ := by
  have hb:=bS_pos G
  have hw:=eW_r (sp:=sp) (M:=M) il a (bS G) hb le_rfl L' []
  have hof:List.ofFn (fun j:Fin (bS G)=>eV (sp.embed a) ⟨bS G - bS G+j.val,by omega⟩) =
      eL (sp.embed a):=by apply List.ofFn_inj.mpr;funext j;congr 1;apply Fin.ext;simp
  rw [show (⟨0,hb⟩ : Fin (bS G))=⟨bS G - bS G,by omega⟩ from Fin.ext (by simp)]
  simpa only [append,hof,show (eL (sp.embed a)).reverseAux []=(eL (sp.embed a)).reverse from rfl] using hw
lemma exLast 
    (a:Bool) (acc:List (OB)) (hacc:∀ x ∈ acc,x.isSome=true) :
    Ri (cM sp M)
      ⟨.eLp,Tape.mk' (ListBlank.mk []) (ListBlank.mk ([some a] ++ [none] ++ acc))⟩
      ⟨.sR default 0 (fun _=>none),Tape.mk' (ListBlank.mk []) (ListBlank.mk (acc ++ eL (sp.embed a)))⟩
      (2*acc.length+3*bS G+8):=by
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,List.singleton_append,Tape.mk'_head,head_mk,Tape.write_mk',tail_mk,cons_mk];subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.move_right_mk',head_mk,List.headI_cons,tail_mk,List.tail_cons,lb_cons_none,map_some];subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.mk'_head,head_mk];subst hM₀
  refine rtrans (t1:=acc.length) (c2:=⟨.eSA true a,Tape.mk' (append acc.reverse (ListBlank.mk [])) (ListBlank.mk [])⟩) (by omega)
    ⟨acc.length,le_rfl,by simpa [append_mk] using scR (cM sp M) (.eSA true a) Option.isSome (fun x hx=>by cases x <;> simp [cM] at hx ⊢) acc hacc (ListBlank.mk []) (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.mk'_head,head_mk,List.headI_nil,opt_def,map_some,Tape.write_mk',tail_mk,List.tail_nil,lb_cons_none];subst hM₀
  refine rtrans (t1:=2*bS G) (by omega) ⟨2*bS G,le_rfl,by rw [eW_f,← append_assoc,← List.reverse_append]⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,map_some];subst hM₀
  have hall':∀ x ∈ acc ++ eL (sp.embed a),x.isSome=true:=fun x hx =>
    (List.mem_append.mp hx).elim (hacc x) (eL_some (sp.embed_ne_default a) x)
  refine rtrans (t1:=acc.length+bS G) (c2:=⟨.eBA true,(Tape.mk' (ListBlank.mk []) (ListBlank.mk (acc ++ eL (sp.embed a)))).move .left⟩) (by omega)
    ⟨(acc ++ eL (sp.embed a)).length,by simp [eL_len],by simpa [append_mk] using scL (cM sp M) (.eBA true) Option.isSome (fun x hx=>by cases x <;> simp [cM] at hx ⊢) (acc ++ eL (sp.embed a)) hall' (ListBlank.mk []) (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.move_left_mk',Tape.mk'_head,head_cons,head_mk,List.headI_nil,opt_def,↓reduceIte,map_some,Tape.move_right_mk',tail_mk,List.tail_nil,lb_cons_none,tail_cons];subst hM₀
  exact (Ri.r _ _).m (by omega)
lemma exCons 
    (a b:Bool) (rest:Word) (acc:List (OB)) (hacc:∀ x ∈ acc,x.isSome=true) :
    Ri (cM sp M)
      ⟨.eLp,Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: b :: rest).map some ++ [none] ++ acc))⟩
      ⟨.eLp,Tape.mk' (ListBlank.mk []) (ListBlank.mk ((b :: rest).map some ++ [none] ++ (acc ++ eL (sp.embed a))))⟩
      (2*rest.length+2*acc.length+3*bS G+14):=by
  let rlist:=(b :: rest).map some
  have hrall:∀ x ∈ rlist,x.isSome=true:=by intro x hx;simp only [rlist,List.mem_map] at hx;rcases hx with ⟨_,_,rfl⟩;rfl
  let Lsep:=(append rlist.reverse (ListBlank.mk [])).cons none
  let acc':=acc ++ eL (sp.embed a)
  have hacc':∀ x ∈ acc',x.isSome=true:=fun x hx=>(List.mem_append.mp hx).elim (hacc x) (eL_some (sp.embed_ne_default a) x)
  change Ri (cM sp M) ⟨CS.eLp,Tape.mk' (ListBlank.mk []) (ListBlank.mk (some a :: (some b :: (rest.map some ++ [none] ++ acc))))⟩ _ _
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.mk'_head,head_mk,List.headI_cons,map_some,Tape.write_mk',tail_mk,List.tail_cons,cons_mk];subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.move_right_mk',head_mk,List.headI_cons,tail_mk,List.tail_cons,lb_cons_none,map_some];subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.mk'_head,head_mk,List.headI_cons,Tape.move_right_mk',tail_mk,List.tail_cons,cons_mk,map_some];subst hM₀
  refine rtrans (t1:=rest.length) (c2:=⟨.eSR a,Tape.mk' (append rlist.reverse (ListBlank.mk [])) (ListBlank.mk (none :: acc))⟩) (by omega) ⟨(rest.map some).length,by simp,by
    simpa [rlist,append_mk,laA,List.reverse_cons,lb_app_s] using scR (cM sp M) (.eSR a) Option.isSome
      (fun x hx=>by cases x <;> simp [cM] at hx ⊢) (rest.map some)
      (by intro x hx;simp only [List.mem_map] at hx;rcases hx with ⟨_,_,rfl⟩;rfl) (ListBlank.mk [some b]) (ListBlank.mk (none :: acc))⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.mk'_head,head_mk,List.headI_cons,Tape.move_right_mk',tail_mk,List.tail_cons,map_some];subst hM₀
  refine rtrans (t1:=acc.length) (c2:=⟨.eSA false a,Tape.mk' (append acc.reverse Lsep) (ListBlank.mk [])⟩) (by omega) ⟨acc.length,le_rfl,by
    simpa [Lsep,append_mk] using scR (cM sp M) (.eSA false a) Option.isSome
      (fun x hx=>by cases x <;> simp [cM] at hx ⊢) acc hacc Lsep (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.mk'_head,head_mk,List.headI_nil,opt_def,map_some,Tape.write_mk',tail_mk,List.tail_nil,lb_cons_none];subst hM₀
  refine rtrans (t1:=2*bS G) (by omega) ⟨2*bS G,le_rfl,by rw [eW_f,← append_assoc,← List.reverse_append]⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,map_some];subst hM₀
  refine rtrans (t1:=acc.length+bS G) (c2:=⟨.eBA false,(Tape.mk' Lsep (ListBlank.mk acc')).move .left⟩) (by omega) ⟨acc'.length,by simp [acc',eL_len],by
    simpa [acc',Lsep,append_mk] using scL (cM sp M) (.eBA false) Option.isSome
      (fun x hx=>by cases x <;> simp [cM] at hx ⊢) acc' hacc' Lsep (ListBlank.mk [])⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Lsep,Tape.move_left_mk',Tape.mk'_head,head_cons,tail_cons,Bool.false_eq_true,↓reduceIte,cons_mk];subst hM₀
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,map_some,Tape.write_self];subst hM₀
  refine rtrans (t1:=rest.length+1) (c2:=⟨.eBR,(Tape.mk' (ListBlank.mk []) (ListBlank.mk (rlist ++ none :: acc'))).move .left⟩) (by omega) ⟨rlist.length,by simp [rlist],by
    simpa [append_mk,laA] using scL (cM sp M) (.eBR) Option.isSome
      (fun x hx=>by cases x <;> simp [cM] at hx ⊢) rlist hrall (ListBlank.mk []) (ListBlank.mk (none :: acc'))⟩ ?_
  refine rstep (by omega) fun _ hM₀ => ?_;simp only [TM0.step,cM,Tape.move_left_mk',Tape.mk'_head,head_cons,head_mk,List.headI_nil,opt_def,map_some,Tape.move_right_mk',tail_mk,List.tail_nil,lb_cons_none,tail_cons];subst hM₀
  simpa [rlist,acc',laA] using (Ri.r _ _).m (by omega)
lemma exNe :
    ∀ (rest:Word) (a:Bool) (acc:List (OB)),(∀ x ∈ acc,x.isSome=true) ->
      Ri (cM sp M)
        ⟨.eLp,Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: rest).map some ++ [none] ++ acc))⟩
        ⟨.sR default 0 (fun _=>none),Tape.mk' (ListBlank.mk []) (ListBlank.mk (acc ++ ((a :: rest).map sp.embed).flatMap eL))⟩
        ((rest.length+1)*(2*rest.length+2*acc.length+2*bS G*rest.length+3*bS G+14))
  | [],a,acc,hacc=>by simpa using (exLast a acc hacc).m (by omega)
  | b :: rest,a,acc,hacc=>by
    have hacc':∀ x ∈ acc ++ eL (sp.embed a),x.isSome=true:=fun x hx =>
      (List.mem_append.mp hx).elim (hacc x) (eL_some (sp.embed_ne_default a) x)
    have hcomb:=(exCons (sp:=sp) (M:=M) a b rest acc hacc).t (exNe rest b (acc ++ eL (sp.embed a)) hacc')
    rw [show acc ++ eL (sp.embed a) ++ ((b :: rest).map sp.embed).flatMap eL =
      acc ++ ((a :: b :: rest).map sp.embed).flatMap eL by simp [laA]] at hcomb
    refine hcomb.m ?_;simp only [length_append,eL_len,length_cons];nlinarith
lemma exFull (xs:Word) :
    Ri (cM sp M) (TM0.init (xs.map some))
      ⟨.sR default 0 (fun _=>none),tT (TM0.init (xs.map sp.embed):TM0.Cfg G Q).Tape⟩
      ((xs.length+1)*(2*xs.length+2*bS G*xs.length+3*bS G+14)):=by
  rw [show tT (TM0.init (xs.map sp.embed):TM0.Cfg G Q).Tape =
    Tape.mk' (ListBlank.mk []) (ListBlank.mk ((xs.map sp.embed).flatMap eL)) by
    simp [TM0.init,Tape.mk₁,Tape.mk₂,tT,tT',flatMap_mk]]
  cases xs with
  | nil =>
    exact (Ri.s (by simp [TM0.init,Tape.mk₁,Tape.mk₂,TM0.step,cM])).m (by simp)
  | cons a rest =>
    rw [show (TM0.init ((a :: rest).map some):TM0.Cfg (OB) (CS G Q)) =
      ⟨.eLp,Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: rest).map some ++ [none] ++ []))⟩ by
      simp only [TM0.init,Tape.mk₁,Tape.mk₂,List.append_nil];congr 2;exact (lb_mk_def _).symm]
    have h':Ri (cM sp M)
        ⟨.eLp,Tape.mk' (ListBlank.mk []) (ListBlank.mk ((a :: rest).map some ++ [none] ++ []))⟩
        ⟨.sR default 0 (fun _=>none),Tape.mk' (ListBlank.mk []) (ListBlank.mk (((a :: rest).map sp.embed).flatMap eL))⟩
        ((rest.length+1)*(2*rest.length+2*bS G*rest.length+3*bS G+14)):=by
      simpa only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero] using exNe (sp:=sp) (M:=M) rest a [] (by simp)
    refine h'.m ?_;simp only [length_cons];nlinarith
lemma fB_r (ans:Bool) :
    ∀ k (hk:k<=bS G) (T:Tape (OB)),
      (tick (cM sp M))^[k+1] (some ⟨.fB ans ⟨k,ltL hk⟩,T⟩) =
        some ⟨.halt,((Tape.move .right)^[k] T).write (some ans)⟩
  | 0,_,T=>by simp [tick,TM0.step,cM]
  | k+1,hk,T=>by
    rw [itS]
    have h1:tick (cM sp M) (some ⟨.fB ans ⟨k+1,ltL hk⟩,T⟩) =
        some ⟨.fB ans ⟨k,ltL (Nat.le_of_succ_le hk)⟩,T.move .right⟩ := by
      simp [tick,TM0.step,cM]
    rw [h1,fB_r ans k (Nat.le_of_succ_le hk) (T.move .right),← itS]
theorem compBit [Fintype Q] {ι : Type} {inp : ι->Word} {out : ι->Bool}
    (sp:ASpec G) (M:TM0.Machine G Q) (c k:ℕ)
    (hrun:∀ i,∃ z,Ri M (TM0.init ((inp i).map sp.embed)) z (c*((inp i).length+1) ^ k) /\
      TM0.step M z=none/\z.Tape.right₀ = ListBlank.mk [sp.embed (out i)]) :
    PolyTransduces inp (fun i=>[out i]):=by
  let b:=bS G
  let C:=(5*b+16)+(c+1)*(5*b+6)
  let K:=2*(k+1)
  apply relabel_pt (cM sp M) C K
  intro i
  rcases hrun i with ⟨z,⟨steps,hsteps_le,hev⟩,hhalt,hout⟩
  have hhd:z.Tape.head=sp.embed (out i):=by
    have :=congrArg ListBlank.head hout;simpa [Tape.right₀] using this
  have hdec:decide (z.Tape.head=sp.embed true)=out i:=by
    rw [hhd];cases out i
    · exact decide_eq_false sp.embed_ne
    · exact decide_eq_true rfl
  have hright_nil:(z.Tape.move .right).right₀ = ListBlank.mk []:=by
    have htl:=congrArg ListBlank.tail hout
    have hz:z.Tape.right=ListBlank.mk []:=by simpa [Tape.right₀] using htl
    rcases z with ⟨q,⟨hd,L,R⟩⟩;dsimp only at hz;subst hz
    simp [Tape.move,Tape.right₀];exact lb_cons_def
  have hfin:Ri (cM sp M)
      ⟨.fB (out i) ⟨b,ltS _⟩,tT z.Tape⟩
      ⟨.halt,(tT (z.Tape.move .right)).write (some (out i))⟩ (b+1):=by
    refine ⟨b+1,le_rfl,?_⟩
    simpa [b,tT_mv] using fB_r (sp:=sp) (M:=M) (out i) (bS G) le_rfl (tT z.Tape)
  have hout_tr:((tT (z.Tape.move .right)).write (some (out i))).right₀ =
      ListBlank.mk [some (out i)]:=by
    have hr0:(tT (z.Tape.move .right)).right₀ = ListBlank.mk []:=by
      simp [tT,tT',hright_nil,flatMap_mk]
    have hr_nil:(tT (z.Tape.move .right)).right=ListBlank.mk []:=by
      have :=congrArg ListBlank.tail hr0;simpa [Tape.right₀] using this
    simp [Tape.right₀,Tape.write,hr_nil]
  have hsh:=simH (sp:=sp) z hhalt;rw [hdec] at hsh
  refine ⟨⟨.halt,(tT (z.Tape.move .right)).write (some (out i))⟩,?_,rfl,by simpa using hout_tr⟩
  have htot:=(exFull (sp:=sp) (M:=M) (inp i)).t (simI (sp:=sp) steps _ z hev) |>.t hsh |>.t hfin
  refine htot.m ?_
  let n:=(inp i).length;let P:=(n+1) ^ (k+1)
  have hP1:1<=P:=Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hpow1:n+1<=P:=by simpa [P] using Nat.le_self_pow (Nat.succ_ne_zero k) (n+1)
  have hpowk:(n+1) ^ k<=P:=Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
  have hsteps_b:steps<=c*P:=le_trans hsteps_le (Nat.mul_le_mul_left c hpowk)
  have hPP:P<=P*P:=Nat.le_mul_of_pos_right P hP1
  have hP2:P*P=(n+1) ^ K:=by simp only [P,K,← Nat.pow_add,two_mul]
  have he1:(n+1)*(2*n+2*b * n+3*b+14)<=(5*b+16)*(P*P):=by
    have h0:2*n+2*b * n+3*b+14<=(5*b+16)*(n+1):=by nlinarith
    have h1:=Nat.mul_le_mul hpow1 (le_trans h0 (Nat.mul_le_mul_left _ hpow1))
    linarith
  have he2:steps*(5*b+3)+(2*b+2)+(b+1)<=(c+1)*(5*b+6)*(P*P):=by
    have h1:steps*(5*b+3)<=(c*P)*(5*b+6):=Nat.mul_le_mul hsteps_b (by omega)
    have h2:c*(5*b+6)*P<=c*(5*b+6)*(P*P):=Nat.mul_le_mul_left _ hPP
    have h3:(5*b+6)*1<=(5*b+6)*(P*P):=Nat.mul_le_mul_left _ (le_trans hP1 hPP)
    linarith
  rw [← hP2];dsimp only [C];linarith
end BlockCompiler
section NandEvaluator
inductive PT where | unv | lt | eq | gt deriving DecidableEq
instance :Fintype PT:=Fintype.ofEquiv (Fin 4)
  ⟨fun | 0=>.unv | 1=>.lt | 2=>.eq | 3=>.gt,fun | .unv=>0 | .lt=>1 | .eq=>2 | .gt=>3,
   fun i=>by fin_cases i <;> rfl,fun t=>by cases t <;> rfl⟩
def pc (z p:ℤ):PT:=if z<p then .lt else if z=p then .eq else .gt
lemma pc_lt {z p:ℤ} (h:z<p):pc z p=.lt:=by simp [pc,h]
lemma pc_eq {z p:ℤ} (h:z=p):pc z p=.eq:=by subst h;simp [pc]
lemma pc_gt {z p:ℤ} (h:p<z):pc z p=.gt:=by simp [pc,not_lt.mpr (le_of_lt h),ne_of_gt h]
lemma pc_ne (z p:ℤ):pc z p≠.unv:=by unfold pc;split_ifs <;> decide
structure ES where
  wire:OB
  desc:OB
  oT:PT
  wT:PT
  dT:PT
  oM:Bool
  deriving DecidableEq
instance :Inhabited ES:=⟨⟨none,none,.unv,.unv,.unv,false⟩⟩
@[simp] lemma es_def:(default:ES)=⟨none,none,.unv,.unv,.unv,false⟩ := rfl
instance :Fintype ES:=Fintype.ofEquiv (OB × OB × PT × PT × PT × Bool)
  ⟨fun ⟨w,d,o,wt,dt,om⟩ => ⟨w,d,o,wt,dt,om⟩,fun s=>(s.wire,s.desc,s.oT,s.wT,s.dT,s.oM),
   fun ⟨_,_,_,_,_,_⟩ => rfl,fun ⟨_,_,_,_,_,_⟩ => rfl⟩
def eS:ASpec ES where
  embed b:=⟨some b,none,.unv,.unv,.unv,false⟩
  embed_ne_default b:=by intro h;cases h
  embed_ne:=by intro h;cases h
def dM:PointedMap ES (OB) where
  f s:=s.desc
  map_pt':=rfl
def bOf:OB->Fin 2 | some true=>1 | _=>0
def blOf:OB->Bool | some true=>true | _=>false
lemma bOf_some (b:Bool):bOf (some b)=if b then 1 else 0:=by cases b <;> rfl
lemma blOf_dec (o:OB):blOf o=decide (bOf o=1):=by cases o with | none=>rfl | some b=>cases b <;> rfl
lemma bOf_nand (o1 o2:OB):bOf (some (!(blOf o1 && blOf o2)))=1 - bOf o1*bOf o2:=by
  rcases o1 with _ | (_ | _) <;> rcases o2 with _ | (_ | _) <;> rfl
inductive WC where | mO | rA | rB (a:Bool) | wD (v:Bool) deriving DecidableEq
instance :Fintype WC:=Fintype.ofEquiv (Fin 6)
  ⟨fun | 0=>.mO | 1=>.rA | 2=>.rB false | 3=>.rB true | 4=>.wD false | 5=>.wD true,
   fun | .mO=>0 | .rA=>1 | .rB false=>2 | .rB true=>3 | .wD false=>4 | .wD true=>5,
   fun i=>by fin_cases i <;> rfl,fun c=>by rcases c with _ | _ | (_ | _) | (_ | _) <;> rfl⟩
inductive RC where | sG | wB (a:Bool) | wD (v:Bool) | nG deriving DecidableEq
instance :Fintype RC:=Fintype.ofEquiv (Fin 6)
  ⟨fun | 0=>.sG | 1=>.wB false | 2=>.wB true | 3=>.wD false | 4=>.wD true | 5=>.nG,
   fun | .sG=>0 | .wB false=>1 | .wB true=>2 | .wD false=>3 | .wD true=>4 | .nG=>5,
   fun i=>by fin_cases i <;> rfl,fun c=>by rcases c with _ | (_ | _) | (_ | _) | _ <;> rfl⟩
inductive SC where | wO | gP deriving DecidableEq
instance :Fintype SC:=Fintype.ofEquiv Bool
  ⟨fun b=>if b then .gP else .wO,fun | .wO=>false | .gP=>true,
   fun b=>by cases b <;> rfl,fun c=>by cases c <;> rfl⟩
inductive EQ (sg:ℕ) where
  | p1I | p1R | p1W | p1B | p2S (q:Fin (sg+1)) | p2T (q:Fin (sg+1)) (d:Dir)
  | q0 | q1 | q2 | q3 | q4 | q5 | q6
  | s0 (sc:SC) | s1 (sc:SC) (m:Bool) | s2 (sc:SC) (m:Bool)
  | w0 (wc:WC) | w1 (wc:WC) (m:Bool) | w2 (wc:WC) (m:Bool)
  | w3 (wc:WC) (m:Bool) | w4 (wc:WC) | w5 (wc:WC) | w6 (wc:WC)
  | w7 (wc:WC) | r0 (rc:RC) | r1 (rc:RC) | r2 (rc:RC)
  | gL | gS | gLn | f0 | f1 | f2 (ans:Bool) | halt
instance {sg:ℕ} : Inhabited (EQ sg):=⟨.p1I⟩
@[simp] lemma eqDef {sg:ℕ} : (default:EQ sg)=.p1I:=rfl
noncomputable instance {sg:ℕ} : Fintype (EQ sg):=by
  classical
  haveI:Fintype Dir:=Fintype.ofEquiv Bool ⟨fun x=>if x then .right else .left,fun | .left=>false | .right=>true,fun x=>by cases x <;> rfl,fun d=>by cases d <;> rfl⟩
  let T:=Fin 34 × Option ((Fin (sg+1) ⊕ SC) ⊕ (WC ⊕ RC)) × Option (Dir ⊕ Bool)
  let n := @Option.none
  let toT:EQ sg->T
    | .p1I=>(0,n,n) | .p1R=>(1,n,n) | .p1W=>(2,n,n) | .p1B=>(3,n,n)
    | .p2S q=>(4,some (.inl (.inl q)),n) | .p2T q d=>(5,some (.inl (.inl q)),some (.inl d))
    | .q0=>(6,n,n) | .q1=>(7,n,n) | .q2=>(8,n,n) | .q3=>(9,n,n)
    | .q4=>(10,n,n) | .q5=>(11,n,n) | .q6=>(12,n,n)
    | .s0 s=>(13,some (.inl (.inr s)),n) | .s1 s m=>(14,some (.inl (.inr s)),some (.inr m))
    | .s2 s m=>(15,some (.inl (.inr s)),some (.inr m)) | .w0 w=>(16,some (.inr (.inl w)),n)
    | .w1 w m=>(17,some (.inr (.inl w)),some (.inr m)) | .w2 w m=>(18,some (.inr (.inl w)),some (.inr m))
    | .w3 w m=>(19,some (.inr (.inl w)),some (.inr m)) | .w4 w=>(20,some (.inr (.inl w)),n)
    | .w5 w=>(21,some (.inr (.inl w)),n) | .w6 w=>(22,some (.inr (.inl w)),n)
    | .w7 w=>(23,some (.inr (.inl w)),n) | .r0 r=>(24,some (.inr (.inr r)),n)
    | .r1 r=>(25,some (.inr (.inr r)),n) | .r2 r=>(26,some (.inr (.inr r)),n)
    | .gL=>(27,n,n) | .gS=>(28,n,n) | .gLn=>(29,n,n) | .f0=>(30,n,n) | .f1=>(31,n,n)
    | .f2 a=>(32,n,some (.inr a)) | .halt=>(33,n,n)
  let fromT:T->Option (EQ sg)
    | (0,_,_)=>some .p1I | (1,_,_)=>some .p1R | (2,_,_)=>some .p1W | (3,_,_)=>some .p1B
    | (4,some (.inl (.inl q)),_)=>some (.p2S q) | (5,some (.inl (.inl q)),some (.inl d))=>some (.p2T q d)
    | (6,_,_)=>some .q0 | (7,_,_)=>some .q1 | (8,_,_)=>some .q2 | (9,_,_)=>some .q3
    | (10,_,_)=>some .q4 | (11,_,_)=>some .q5 | (12,_,_)=>some .q6
    | (13,some (.inl (.inr s)),_)=>some (.s0 s) | (14,some (.inl (.inr s)),some (.inr m))=>some (.s1 s m)
    | (15,some (.inl (.inr s)),some (.inr m))=>some (.s2 s m) | (16,some (.inr (.inl w)),_)=>some (.w0 w)
    | (17,some (.inr (.inl w)),some (.inr m))=>some (.w1 w m) | (18,some (.inr (.inl w)),some (.inr m))=>some (.w2 w m)
    | (19,some (.inr (.inl w)),some (.inr m))=>some (.w3 w m) | (20,some (.inr (.inl w)),_)=>some (.w4 w)
    | (21,some (.inr (.inl w)),_)=>some (.w5 w) | (22,some (.inr (.inl w)),_)=>some (.w6 w)
    | (23,some (.inr (.inl w)),_)=>some (.w7 w) | (24,some (.inr (.inr r)),_)=>some (.r0 r)
    | (25,some (.inr (.inr r)),_)=>some (.r1 r) | (26,some (.inr (.inr r)),_)=>some (.r2 r)
    | (27,_,_)=>some .gL | (28,_,_)=>some .gS | (29,_,_)=>some .gLn | (30,_,_)=>some .f0 | (31,_,_)=>some .f1
    | (32,_,some (.inr a))=>some (.f2 a) | (33,_,_)=>some .halt | _=>none
  have hl:∀ x:EQ sg,fromT (toT x)=some x:=fun x=>by cases x <;> rfl
  exact Fintype.ofInjective toT fun x y h=>Option.some.inj (by rw [← hl x,← hl y,h])
def advD (s:ES):ES:=if s.oT=.unv then { s with oT:=.gt,wT:=.gt,dT:=.eq } else { s with dT:=.eq }
def advW (s:ES):ES:=if s.oT=.unv then { s with oT:=.gt,wT:=.eq,dT:=.gt } else { s with wT:=.eq }
lemma advD_f (s:ES):(advD s).wire=s.wire/\(advD s).desc=s.desc/\(advD s).oM=s.oM:=by unfold advD;split_ifs <;> exact ⟨rfl,rfl,rfl⟩
lemma advW_f (s:ES):(advW s).wire=s.wire/\(advW s).desc=s.desc/\(advW s).oM=s.oM:=by unfold advW;split_ifs <;> exact ⟨rfl,rfl,rfl⟩
def scN {sg:ℕ} : SC->EQ sg | .wO=>.w0 .mO | .gP=>.gL
def rcN {sg:ℕ} : RC->EQ sg | .sG=>.s0 .gP | .wB a=>.w0 (.rB a) | .wD v=>.w0 (.wD v) | .nG=>.gL
def eM {sg:ℕ} (Mg:Machine sg):TM0.Machine ES (EQ sg):=fun q s =>
  match q with
  | .p1I=>match s.wire with
    | none=>some (.p2S 0,.write { s with oT:=.eq,wT:=.eq })
    | some _=>some (.p1R,.write { s with desc:=some true,oT:=.eq,wT:=.eq })
  | .p1R=>some (.p1W,.move .right)
  | .p1W=>match s.wire with
    | some _=>some (.p1R,.write { s with desc:=some true,oT:=.gt,wT:=.gt })
    | none=>some (.p1B,.write { s with oT:=.gt,wT:=.gt })
  | .p1B=>match s.oT with | .lt=>some (.p1B,.move .right) | .gt=>some (.p1B,.move .left) | _=>some (.p2S 0,.write s)
  | .p2S gq=>match Mg gq s.desc with
    | none=>some (.q0,.write s)
    | some (gq',.write a)=>some (.p2S gq',.write { s with desc:=a })
    | some (gq',.move d)=>some (.p2T gq' d,.move d)
  | .p2T gq d=>match s.oT with
    | .unv=>match d with
      | .right=>some (.p2S gq,.write { s with oT:=.gt,wT:=.gt })
      | .left=>some (.p2S gq,.write { s with oT:=.lt,wT:=.lt })
    | _=>some (.p2S gq,.write s)
  | .q0=>some (.q1,.write { s with dT:=.eq })
  | .q1=>some (.q2,.move .left)
  | .q2=>match s.oT with | .unv=>some (.q3,.move .right) | _=>some (.q1,.write { s with dT:=.lt })
  | .q3=>match s.dT with | .lt=>some (.q3,.move .right) | .gt=>some (.q3,.move .left) | _=>some (.q4,.write s)
  | .q4=>some (.q5,.move .right)
  | .q5=>match s.oT with | .unv=>some (.q6,.move .left) | _=>some (.q4,.write { s with dT:=.gt })
  | .q6=>match s.dT with | .lt=>some (.q6,.move .right) | .gt=>some (.q6,.move .left) | _=>some (.s0 .wO,.write s)
  | .s0 sc=>match s.desc with
    | some true=>some (.s1 sc true,.write { s with dT:=.lt })
    | some false=>some (.s1 sc false,.write { s with dT:=.lt })
    | none=>none
  | .s1 sc m=>some (.s2 sc m,.move .right)
  | .s2 sc m=>some (if m then .s0 sc else scN sc,.write (advD s))
  | .w0 wc=>match s.desc with
    | some true=>some (.w1 wc true,.write { s with dT:=.lt })
    | some false=>some (.w1 wc false,.write { s with dT:=.lt })
    | none=>none
  | .w1 wc m=>some (.w2 wc m,.move .right)
  | .w2 wc m=>some (.w3 wc m,.write (advD s))
  | .w3 wc m=>match s.wT with
    | .lt=>some (.w3 wc m,.move .right) | .gt=>some (.w3 wc m,.move .left)
    | _=>if m then some (.w4 wc,.write { s with wT:=.lt }) else some (.w7 wc,.write s)
  | .w4 wc=>some (.w5 wc,.move .right)
  | .w5 wc=>some (.w6 wc,.write (advW s))
  | .w6 wc=>match s.dT with
    | .lt=>some (.w6 wc,.move .right) | .gt=>some (.w6 wc,.move .left)
    | _=>some (.w0 wc,.write s)
  | .w7 wc=>match wc with
    | .mO=>some (.r0 .sG,.write { s with oM:=true })
    | .rA=>some (.r0 (.wB (blOf s.wire)),.write s)
    | .rB a=>some (.r0 (.wD (!(a && blOf s.wire))),.write s)
    | .wD v=>some (.r0 .nG,.write { s with wire:=some v })
  | .r0 rc=>match s.oT with
    | .eq=>some (.r2 rc,.write { s with wT:=.eq })
    | _=>some (.r1 rc,.write { s with wT:=.gt })
  | .r1 rc=>some (.r0 rc,.move .left)
  | .r2 rc=>match s.dT with
    | .lt=>some (.r2 rc,.move .right) | .gt=>some (.r2 rc,.move .left)
    | _=>some (rcN rc,.write s)
  | .gL=>match s.desc with
    | some false=>some (.gS,.write { s with dT:=.lt })
    | none=>some (.f0,.write s) | _=>none
  | .gS=>some (.gLn,.move .right)
  | .gLn=>some (.w0 .rA,.write (advD s))
  | .f0=>match s.oT with
    | .lt=>some (.f0,.move .right) | .gt=>some (.f0,.move .left) | _=>some (.f1,.write s)
  | .f1=>if s.oM then some (.f2 (blOf s.wire),.write s) else some (.f1,.move .right)
  | .f2 a=>match s.oT with | .unv=>some (.halt,.write (eS.embed a)) | _=>some (.f2 a,.move .right)
  | .halt=>none
def cA (T:Tape ES) (pos z:ℤ):ES:=T.nth (z - pos)
lemma cS (T:Tape ES) (pos:ℤ):cA T pos pos=T.head:=by simp [cA]
lemma cW (T:Tape ES) (pos z:ℤ) (a:ES):cA (T.write a) pos z=if z=pos then a else cA T pos z:=by simp only [cA,Tape.write_nth,sub_eq_zero]
lemma cR (T:Tape ES) (pos z:ℤ):cA (T.move .right) (pos+1) z=cA T pos z:=by simp only [cA,Tape.move_right_nth];congr 1;omega
lemma cL (T:Tape ES) (pos z:ℤ):cA (T.move .left) (pos - 1) z=cA T pos z:=by simp only [cA,Tape.move_left_nth];congr 1;omega
lemma lb_map {Γ1 Γ2:Type*} [Inhabited Γ1] [Inhabited Γ2] (f:PointedMap Γ1 Γ2) (L:ListBlank Γ1) (n:ℕ):(L.map f).nth n=f (L.nth n):=by
  induction L using ListBlank.induction_on with | _ l =>
  simp only [map_mk,nth_mk]
  by_cases h:n<l.length
  · rw [List.getI_eq_getElem _ (by simp [h]),List.getI_eq_getElem _ h,List.getElem_map]
  · rw [List.getI_eq_default _ (by simp;omega),List.getI_eq_default _ (by omega),f.map_pt]
lemma t_map {Γ1 Γ2:Type*} [Inhabited Γ1] [Inhabited Γ2] (f:PointedMap Γ1 Γ2) (T:Tape Γ1) (i:ℤ):(T.map f).nth i=f (T.nth i):=by
  cases i with
  | ofNat n=>cases n with | zero=>rfl | succ n=>simp [Tape.nth,Tape.map,lb_map]
  | negSucc n=>simp [Tape.nth,Tape.map]
lemma t_ext {Γ : Type*} [Inhabited Γ] {T1 T2:Tape Γ} (h:∀ i:ℤ,T1.nth i=T2.nth i):T1=T2:=by
  rcases T1 with ⟨h1,l1,r1⟩;rcases T2 with ⟨h2,l2,r2⟩
  have hh:h1=h2:=h 0;have hl:l1=l2:=ListBlank.ext fun n=>h (Int.negSucc n)
  have hr:r1=r2:=ListBlank.ext fun n=>h ((n+1:ℕ):ℤ);subst hh;subst hl;subst hr;rfl
lemma t_mk1 {Γ : Type*} [Inhabited Γ] (l:List Γ) (i:ℤ) :
    (Tape.mk₁ l).nth i=if h:0<=i/\i.toNat<l.length then l[i.toNat] else default:=by
  cases i with
  | ofNat k =>
    rw [Int.ofNat_eq_coe,Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,nth_mk];simp only [Nat.cast_nonneg,Int.toNat_natCast,true_and]
    by_cases h:k<l.length
    · rw [dif_pos h,List.getI_eq_getElem _ h]
    · rw [dif_neg h,List.getI_eq_default _ (by omega)]
  | negSucc k=>rw [dif_neg (by omega)];simp [Tape.mk₁,Tape.mk₂,Tape.mk',Tape.nth,nth_mk]
lemma lb_c (pref suff:Word) (a:Bool):(ListBlank.mk ((pref ++ a :: suff).map some)).nth pref.length=some a:=by
  rw [nth_mk,List.getI_eq_getElem _ (by simp)];simp
lemma lb_e (desc:Word):(ListBlank.mk (desc.map some)).nth desc.length=none:=by
  rw [nth_mk,List.getI_eq_default _ (by simp)];rfl
lemma lb_fT (pref suff:Word) (m k:ℕ) (hk:k<m):(ListBlank.mk ((pref ++ field m ++ suff).map some)).nth (pref.length+k)=some true:=by
  rw [nth_mk,List.getI_eq_getElem _ (by simp [field];omega)]
  simp [laA,field,hk,List.getElem_append_left,List.getElem_append_right]
lemma lb_fF (pref suff:Word) (m:ℕ):(ListBlank.mk ((pref ++ field m ++ suff).map some)).nth (pref.length+m)=some false:=by
  rw [nth_mk,List.getI_eq_getElem _ (by simp [field])]
  simp [laA,field,List.getElem_append_left,List.getElem_append_right]
lemma seekPos {Λ : Type*} [Inhabited Λ] (M:TM0.Machine ES Λ) (q : Λ) (tag:ES->PT)
    (hR:∀ s,tag s=.lt->M q s=some (q,.move .right)) (hL:∀ s,tag s=.gt->M q s=some (q,.move .left)) :
    ∀ (d:ℕ) (T:Tape ES) (pos tgt lo hi:ℤ),(tgt - pos).natAbs=d->lo<=pos->pos<=hi->lo<=tgt->tgt<=hi ->
      (∀ z,lo<=z/\z<=hi->tag (cA T pos z)=pc z tgt) ->
      ∃ T',Ri M ⟨q,T⟩ ⟨q,T'⟩ d/\(∀ z,cA T' tgt z=cA T pos z)
  | 0,T,pos,tgt,_,_,hd,_,_,_,_,_=>by obtain rfl:pos=tgt:=(by omega);exact ⟨T,Ri.r _ _,fun _=>rfl⟩
  | d+1,T,pos,tgt,lo,hi,hd,hlp,hph,hlt,hth,htag=>by
    by_cases h:pos<tgt
    · have h1:TM0.step M ⟨q,T⟩ = some ⟨q,T.move .right⟩ := by simp [TM0.step,hR T.head (by rw [← cS T pos,htag pos ⟨hlp,hph⟩,pc_lt h])]
      rcases seekPos M q tag hR hL d (T.move .right) (pos+1) tgt lo hi (by omega) (by omega) (by omega) hlt hth (fun z hz=>by rw [cR];exact htag z hz) with ⟨T',hr,hc⟩
      exact ⟨T',(Ri.st h1 hr).m (by omega),fun z=>by rw [hc z,cR]⟩
    · have h1:TM0.step M ⟨q,T⟩ = some ⟨q,T.move .left⟩ := by simp [TM0.step,hL T.head (by rw [← cS T pos,htag pos ⟨hlp,hph⟩,pc_gt (by omega)])]
      rcases seekPos M q tag hR hL d (T.move .left) (pos - 1) tgt lo hi (by omega) (by omega) (by omega) hlt hth (fun z hz=>by rw [cL];exact htag z hz) with ⟨T',hr,hc⟩
      exact ⟨T',(Ri.st h1 hr).m (by omega),fun z=>by rw [hc z,cL]⟩
structure GI (x:Word) (T:Tape ES) (pos lo hi:ℤ) (cT:Tape (OB)):Prop where
  lp:lo<=pos
  ph:pos<=hi
  l0:lo<=0
  h0:0<=hi
  oT:∀ z,lo<=z/\z<=hi->(cA T pos z).oT=pc z 0/\(cA T pos z).wT=pc z 0
  dT:∀ z,(cA T pos z).dT=.unv
  oM:∀ z,(cA T pos z).oM=false
  outB:∀ z,z<lo\/hi<z->cA T pos z=default
  wire:∀ z:ℤ,(cA T pos z).wire=if h:0<=z/\z.toNat<x.length then some x[z.toNat] else none
  desc:T.map dM=cT
lemma p1W_l {sg:ℕ} (Mg:Machine sg) (x:Word) :
    ∀ (rem k:ℕ) (T:Tape ES),k+rem=x.length->1<=k ->
      (∀ z:ℤ,cA T (k:ℤ) z=if h:0<=z/\z.toNat<x.length then
        if z<k then ⟨some x[z.toNat],some true,pc z 0,pc z 0,.unv,false⟩ else eS.embed x[z.toNat] else default) ->
      ∃ T',Ri (eM Mg) ⟨.p1W,T⟩ ⟨.p1B,T'⟩ (2*rem+1) /\
        (∀ z:ℤ,cA T' (x.length:ℤ) z=if h:0<=z/\z.toNat<x.length then
          ⟨some x[z.toNat],some true,pc z 0,pc z 0,.unv,false⟩ else if z=(x.length:ℤ) then ⟨none,none,.gt,.gt,.unv,false⟩ else default)
  | 0,k,T,hk,_,hc=>by
    have hke:k=x.length:=by omega
    rw [hke] at hc
    have hh:T.head=default:=by rw [← cS T (x.length:ℤ),hc];simp [show ¬(0<=(x.length:ℤ)/\(x.length:ℤ).toNat<x.length) by omega]
    let T1:=T.write { T.head with oT:=.gt,wT:=.gt }
    refine ⟨T1,(Ri.s (by simp [TM0.step,eM,hh,T1])).m (by omega),fun z => ?_⟩
    dsimp only [T1];rw [cW,hh,hc z];by_cases hz:z=(x.length:ℤ)
    · subst z;simp [show ¬(0<=(x.length:ℤ)/\(x.length:ℤ).toNat<x.length) by omega]
    · simp only [hz,↓reduceIte];split_ifs with h1' h2' <;> first | rfl | omega
  | rem+1,k,T,hk,hk1,hc=>by
    have hkl:k<x.length:=by omega
    have hcond:0<=(k:ℤ)/\(k:ℤ).toNat<x.length:=⟨by omega,by simpa using hkl⟩
    have hh:T.head=eS.embed x[k]:=by rw [← cS T (k:ℤ),hc];simp [hcond,hkl,Int.toNat_natCast]
    let T1:=(T.write { T.head with desc:=some true,oT:=.gt,wT:=.gt }).move .right
    have h1:TM0.step (eM Mg) ⟨.p1W,T⟩ = some ⟨.p1R,T.write { T.head with desc:=some true,oT:=.gt,wT:=.gt }⟩ := by simp [TM0.step,eM,hh,eS]
    have h2:TM0.step (eM Mg) ⟨.p1R,T.write { T.head with desc:=some true,oT:=.gt,wT:=.gt }⟩ = some ⟨.p1W,T1⟩ := by simp [TM0.step,eM,T1]
    have hc1:∀ z:ℤ,cA T1 ((k+1:ℕ):ℤ) z=if h:0<=z/\z.toNat<x.length then
        if z<((k+1:ℕ):ℤ) then ⟨some x[z.toNat],some true,pc z 0,pc z 0,.unv,false⟩ else eS.embed x[z.toNat] else default:=by
      intro z;rw [show ((k+1:ℕ):ℤ)=(k:ℤ)+1 by omega];dsimp only [T1];rw [cR,cW,hh,hc z]
      by_cases hz:z=(k:ℤ)
      · subst z;simp [hcond,hkl,eS,pc_gt (by omega:(0:ℤ)<(k:ℤ)),Int.toNat_natCast]
      · simp only [hz,↓reduceIte];by_cases h0:0<=z/\z.toNat<x.length
        · simp only [h0,↓reduceDIte,show (z<(k:ℤ))↔(z<(k:ℤ)+1) by omega]
        · simp [h0]
    rcases p1W_l Mg x rem (k+1) T1 (by omega) (by omega) hc1 with ⟨T',hr,hc'⟩
    exact ⟨T',(Ri.st h1 <| Ri.st h2 hr).m (by omega),hc'⟩
lemma p1_r {sg:ℕ} (Mg:Machine sg) (x:Word) :
    ∃ T,Ri (eM Mg) (TM0.init (x.map eS.embed)) ⟨.p2S 0,T⟩ (3*x.length+4) /\
      GI x T 0 0 (x.length:ℤ) (Tape.mk₁ ((List.replicate x.length true).map some)):=by
  cases hx:x with
  | nil =>
    let T:=(Tape.mk₁ ([]:List ES)).write { (default:ES) with oT:=.eq,wT:=.eq }
    refine ⟨T,(Ri.s (by simp [TM0.init,TM0.step,eM,Tape.mk₁,Tape.mk₂,Tape.mk',T])).m (by simp),le_rfl,le_rfl,le_rfl,le_rfl,
      fun z ⟨h1,h2⟩ => by obtain rfl:z=0:=(by simp at h2;omega);simp [T,cW,pc],
      fun z=>by dsimp only [T];rw [cW];split_ifs <;> simp [cA,t_mk1],
      fun z=>by dsimp only [T];rw [cW];split_ifs <;> simp [cA,t_mk1],
      fun z hz=>by simp only [List.length_nil,Nat.cast_zero] at hz;simp [T,cW,show z≠0 by omega,cA,t_mk1],
      fun z=>by dsimp only [T];rw [cW];by_cases hz:z=0;{ rw [if_pos hz];simp };{ rw [if_neg hz];simp [cA,t_mk1] },?_⟩
    apply t_ext;intro i;rw [t_map,show T.nth i=cA T 0 i by simp [cA]];dsimp only [T,dM];rw [cW];split_ifs <;> simp [cA,t_mk1,opt_def]
  | cons b bs =>
    let T0:Tape ES:=Tape.mk₁ ((b :: bs).map eS.embed)
    let T1:=(T0.write { eS.embed b with desc:=some true,oT:=.eq,wT:=.eq }).move .right
    have h1:TM0.step (eM Mg) (TM0.init ((b :: bs).map eS.embed))=some ⟨.p1R,T0.write { eS.embed b with desc:=some true,oT:=.eq,wT:=.eq }⟩ := by
      simp [TM0.init,TM0.step,eM,T0,eS,Tape.mk₁,Tape.mk₂,Tape.mk']
    have h2:TM0.step (eM Mg) ⟨.p1R,T0.write { eS.embed b with desc:=some true,oT:=.eq,wT:=.eq }⟩ = some ⟨.p1W,T1⟩ := by simp [TM0.step,eM,T1]
    have hc1:∀ z:ℤ,cA T1 (1:ℤ) z=if h:0<=z/\z.toNat<(b :: bs).length then
        if z<(1:ℤ) then ⟨some (b :: bs)[z.toNat],some true,pc z 0,pc z 0,.unv,false⟩ else eS.embed (b :: bs)[z.toNat] else default:=by
      intro z;dsimp only [T1];rw [show (1:ℤ)=0+1 by rfl,cR,cW]
      by_cases hz:z=0
      · subst z;simp [eS,pc]
      · rw [if_neg hz,show cA T0 0 z=T0.nth z by simp [cA],t_mk1]
        by_cases h0:0<=z/\z.toNat<(b :: bs).length
        · have h0':0<=z/\z.toNat<((b :: bs).map eS.embed).length:=by simpa using h0
          rw [dif_pos h0',dif_pos h0,if_neg (by omega)];exact List.getElem_map _
        · have h0' : ¬(0<=z/\z.toNat<((b :: bs).map eS.embed).length):=by simpa using h0
          rw [dif_neg h0',dif_neg h0]
    rcases p1W_l Mg (b :: bs) bs.length 1 T1 (by simp;omega) le_rfl hc1 with ⟨T2,hl,hc2⟩
    have ht2:∀ z,0<=z/\z<=((b :: bs).length:ℤ)->(cA T2 ((b :: bs).length:ℤ) z).oT=pc z 0/\(cA T2 ((b :: bs).length:ℤ) z).wT=pc z 0:=by
      intro z ⟨hlo,hhi⟩;rw [hc2 z]
      by_cases hlt:z<((b :: bs).length:ℤ)
      · rw [dif_pos ⟨hlo,by omega⟩];exact ⟨rfl,rfl⟩
      · obtain rfl:z=((b :: bs).length:ℤ):=(by omega)
        rw [dif_neg (by omega),if_pos rfl];exact ⟨(pc_gt (by simp)).symm,(pc_gt (by simp)).symm⟩
    rcases seekPos (eM Mg) .p1B ES.oT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h])
        (b :: bs).length T2 ((b :: bs).length:ℤ) 0 0 ((b :: bs).length:ℤ) (by omega) (by omega) le_rfl le_rfl (by omega) (fun z hz=>(ht2 z hz).1) with ⟨T3,hb,hc3⟩
    have hh3:T3.head.oT=.eq:=by rw [← cS T3 0,hc3 0,(ht2 0 ⟨le_rfl,by omega⟩).1,pc_eq rfl]
    have h4:TM0.step (eM Mg) ⟨.p1B,T3⟩ = some ⟨.p2S 0,T3⟩ := by simp [TM0.step,eM,hh3]
    refine ⟨T3,(Ri.st h1 <| Ri.st h2 <| hl.t hb |>.t (Ri.s h4)).m (by simp;omega),
      le_rfl,by omega,le_rfl,by omega,fun z hz=>by rw [hc3 z];exact ht2 z hz,
      fun z=>by rw [hc3 z,hc2 z];split_ifs <;> rfl,fun z=>by rw [hc3 z,hc2 z];split_ifs <;> rfl,
      fun z hz=>by rw [hc3 z,hc2 z,dif_neg (by omega),if_neg (by omega)],
      fun z=>by rw [hc3 z,hc2 z];split_ifs <;> rfl,?_⟩
    apply t_ext;intro i;rw [t_map,show T3.nth i=cA T3 0 i by simp [cA]];dsimp only [dM];rw [hc3 i,hc2 i,t_mk1]
    by_cases h0:0<=i/\i.toNat<(b :: bs).length
    · have h0':0<=i/\i.toNat<((List.replicate (b :: bs).length true).map some).length:=by simpa using h0
      rw [dif_pos h0,dif_pos h0'];simp
    · have h0' : ¬(0<=i/\i.toNat<((List.replicate (b :: bs).length true).map some).length):=by simpa using h0
      rw [dif_neg h0,dif_neg h0'];split_ifs <;> rfl
lemma p2_mv {sg:ℕ} (Mg:Machine sg) (x:Word) (q':Fin (sg+1)) (d:Dir)
    (T1:Tape ES) (pos lo hi:ℤ) (Tap:Tape (OB)) (h:GI x T1 pos lo hi Tap) :
    let δ : ℤ := match d with | .right=>1 | .left => -1
    ∃ T' lo' hi',Ri (eM Mg) ⟨.p2T q' d,T1.move d⟩ ⟨.p2S q',T'⟩ 1/\GI x T' (pos + δ) lo' hi' (Tap.move d)/\lo - 1<=lo'/\hi'<=hi+1:=by
  intro δ;let Tm:=T1.move d
  have hmv:∀ z,cA Tm (pos + δ) z=cA T1 pos z:=by cases d <;> intro z;exact cL T1 pos z;exact cR T1 pos z
  by_cases hin:lo<=pos + δ/\pos + δ<=hi
  · have hv:Tm.head.oT≠.unv:=by rw [← cS Tm (pos + δ),hmv,(h.oT _ hin).1];exact pc_ne _ _
    have hs:TM0.step (eM Mg) ⟨.p2T q' d,Tm⟩ = some ⟨.p2S q',Tm⟩ := by cases ho:Tm.head.oT <;> simp [TM0.step,eM,ho] at hv ⊢
    exact ⟨Tm,lo,hi,Ri.s hs,⟨hin.1,hin.2,h.l0,h.h0,fun z hz=>by rw [hmv];exact h.oT z hz,fun z=>by rw [hmv];exact h.dT z,
      fun z=>by rw [hmv];exact h.oM z,fun z hz=>by rw [hmv];exact h.outB z hz,fun z=>by rw [hmv];exact h.wire z,by rw [Tape.map_move,h.desc]⟩,by omega,by omega⟩
  · have hdef:Tm.head=default:=by rw [← cS Tm (pos + δ),hmv];exact h.outB _ (by omega)
    let tg:PT:=match d with | .right=>.gt | .left=>.lt
    let T':=Tm.write { Tm.head with oT:=tg,wT:=tg }
    have hs:TM0.step (eM Mg) ⟨.p2T q' d,Tm⟩ = some ⟨.p2S q',T'⟩ := by cases d <;> simp [TM0.step,eM,hdef,T',tg]
    have htg:tg=pc (pos + δ) 0:=by
      cases d
      · exact (pc_lt (by have :=h.lp;have :=h.ph;have :=h.l0;dsimp only [δ] at *;omega)).symm
      · exact (pc_gt (by have :=h.lp;have :=h.ph;have :=h.h0;dsimp only [δ] at *;omega)).symm
    let lo':=min lo (pos + δ);let hi':=max hi (pos + δ)
    refine ⟨T',lo',hi',Ri.s hs,⟨min_le_right _ _,le_max_right _ _,le_trans (min_le_left _ _) h.l0,le_trans h.h0 (le_max_left _ _),
      fun z hz=>by dsimp only [T'];rw [cW];by_cases e:z=pos + δ;{ subst z;simp [htg] };{ rw [if_neg e,hmv];exact h.oT z (by cases d <;> dsimp only [lo',hi',δ] at * <;> have :=h.lp <;> have :=h.ph <;> omega) },
      fun z=>by dsimp only [T'];rw [cW];by_cases e:z=pos + δ;{ subst z;simp [hdef] };{ rw [if_neg e,hmv];exact h.dT z },
      fun z=>by dsimp only [T'];rw [cW];by_cases e:z=pos + δ;{ subst z;simp [hdef] };{ rw [if_neg e,hmv];exact h.oM z },
      fun z hz=>by dsimp only [T'];rw [cW,if_neg (by dsimp only [lo',hi'] at hz;omega),hmv];exact h.outB z (by dsimp only [lo',hi'] at hz;omega),
      fun z=>by dsimp only [T'];rw [cW];by_cases e:z=pos + δ;{ subst z;rw [if_pos rfl];dsimp only;rw [← cS Tm (pos + δ),hmv];exact h.wire _ };{ rw [if_neg e,hmv];exact h.wire z },
      by apply t_ext;intro i;rw [t_map,← h.desc,← Tape.map_move,t_map];dsimp only [T'];rw [Tape.write_nth];by_cases e:i=0;{ subst e;simp [dM,Tm] };{ simp [e,dM,Tm] }⟩,
      by cases d <;> dsimp only [lo',δ] <;> have :=h.lp <;> omega,by cases d <;> dsimp only [hi',δ] <;> have :=h.ph <;> omega⟩
lemma p2_sim {sg:ℕ} (Mg:Machine sg) (x:Word) :
    ∀ (k:ℕ) (c1 c2:TM0.Cfg (OB) (Fin (sg+1))) (T1:Tape ES) (pos1 lo1 hi1:ℤ),
      (tick Mg)^[k] (some c1)=some c2->GI x T1 pos1 lo1 hi1 c1.Tape ->
      ∃ T2 pos2 lo2 hi2,Ri (eM Mg) ⟨.p2S c1.q,T1⟩ ⟨.p2S c2.q,T2⟩ (2*k)/\GI x T2 pos2 lo2 hi2 c2.Tape/\lo1 - k<=lo2/\hi2<=hi1+k
  | 0,c1,c2,T1,pos1,lo1,hi1,he,hinv=>by simp only [Function.iterate_zero_apply,Option.some.injEq] at he;subst he;exact ⟨T1,pos1,lo1,hi1,Ri.r _ _,hinv,by omega,by omega⟩
  | k+1,c1,c2,T1,pos1,lo1,hi1,he,hinv=>by
    rw [itS] at he
    cases hs:TM0.step Mg c1 with
    | none=>simp only [tick,bind_some,hs] at he;rw [tk_none] at he;cases he
    | some mid =>
      simp only [tick,bind_some,hs] at he;rcases c1 with ⟨q1,Tap1⟩;dsimp only at hinv
      simp only [TM0.step,map_eq_some_iff] at hs;rcases hs with ⟨⟨q',act⟩,hM,rfl⟩
      have hhd:T1.head.desc=Tap1.head:=by have :=congrArg Tape.head hinv.desc;simpa [dM] using this
      rw [← hhd] at hM
      cases act with
      | write a =>
        let T1':=T1.write { T1.head with desc:=a }
        have h1:TM0.step (eM Mg) ⟨.p2S q1,T1⟩ = some ⟨.p2S q',T1'⟩ := by simp [TM0.step,eM,hM,T1']
        have hinv':GI x T1' pos1 lo1 hi1 (Tap1.write a):=by
          refine ⟨hinv.lp,hinv.ph,hinv.l0,hinv.h0,
            fun z hz=>by dsimp only [T1'];rw [cW];by_cases e:z=pos1;{ subst z;simpa [cS] using hinv.oT _ hz };{ rw [if_neg e];exact hinv.oT z hz },
            fun z=>by dsimp only [T1'];rw [cW];by_cases e:z=pos1;{ subst z;simpa [cS] using hinv.dT pos1 };{ rw [if_neg e];exact hinv.dT z },
            fun z=>by dsimp only [T1'];rw [cW];by_cases e:z=pos1;{ subst z;simpa [cS] using hinv.oM pos1 };{ rw [if_neg e];exact hinv.oM z },
            fun z hz=>by dsimp only [T1'];rw [cW,if_neg (by have :=hinv.lp;have :=hinv.ph;omega)];exact hinv.outB z hz,
            fun z=>by dsimp only [T1'];rw [cW];by_cases e:z=pos1;{ subst z;simpa [cS] using hinv.wire pos1 };{ rw [if_neg e];exact hinv.wire z },?_⟩
          apply t_ext;intro i;rw [t_map,Tape.write_nth,Tape.write_nth]
          by_cases e:i=0;{ subst e;simp [dM] };{ simp only [e,↓reduceIte,← t_map,hinv.desc] }
        rcases p2_sim Mg x k ⟨q',Tap1.write a⟩ c2 T1' pos1 lo1 hi1 he hinv' with ⟨T2,p2,l2,h2,hr,hi2,hl2,hh2⟩
        exact ⟨T2,p2,l2,h2,(Ri.st h1 hr).m (by omega),hi2,by omega,by omega⟩
      | move d =>
        have h1:TM0.step (eM Mg) ⟨.p2S q1,T1⟩ = some ⟨.p2T q' d,T1.move d⟩ := by simp [TM0.step,eM,hM]
        rcases p2_mv Mg x q' d T1 pos1 lo1 hi1 Tap1 hinv with ⟨T1',lo',hi',h2,hinv',hlo',hhi'⟩
        rcases p2_sim Mg x k ⟨q',Tap1.move d⟩ c2 T1' _ lo' hi' he hinv' with ⟨T2,p2,l2,hu2,hr,hi2,hl2,hh2⟩
        exact ⟨T2,p2,l2,hu2,(Ri.st h1 <| h2.t hr).m (by omega),hi2,by omega,by omega⟩
structure EI {n:ℕ} (C:Program Nand n) (desc:Word) (p:ℤ)
    (T:Tape ES) (pos lo hi wP dP:ℤ) (v:Bits (n+C.ancillas)) (om:Bool):Prop where
  lp:lo<=pos
  ph:pos<=hi
  l0:lo<=0
  h0:0<=hi
  lw:lo<=wP
  wh:wP<=hi
  ld:lo<=dP
  dh:dP<=hi
  tags:∀ z,lo<=z/\z<=hi->(cA T pos z).oT=pc z 0/\(cA T pos z).wT=pc z wP/\(cA T pos z).dT=pc z dP
  outB:∀ z,z<lo\/hi<z->cA T pos z=default
  wire:∀ i:Fin (n+C.ancillas),bOf (cA T pos (i.val:ℤ)).wire=v i
  desc:∀ j:ℕ,(cA T pos (p+j)).desc=(ListBlank.mk (desc.map some)).nth j
  oM:∀ z:ℤ,(cA T pos z).oM=(om && decide (z=(C.output.val:ℤ)))
lemma EI.recen {n:ℕ} {C:Program Nand n} {desc:Word} {p pos pos' lo hi wP dP:ℤ} {T T':Tape ES}
    {v:Bits (n+C.ancillas)} {om:Bool} (h:EI C desc p T pos lo hi wP dP v om) (hl:lo<=pos') (hh:pos'<=hi)
    (hc:∀ z,cA T' pos' z=cA T pos z):EI C desc p T' pos' lo hi wP dP v om :=
  ⟨hl,hh,h.l0,h.h0,h.lw,h.wh,h.ld,h.dh,fun z hz=>by rw [hc z];exact h.tags z hz,
    fun z hz=>by rw [hc z];exact h.outB z hz,fun i=>by rw [hc _];exact h.wire i,
    fun j=>by rw [hc _];exact h.desc j,fun z=>by rw [hc z];exact h.oM z⟩
lemma seekE {sg n:ℕ} {Mg:Machine sg} {C:Program Nand n} {desc:Word} {p pos tgt lo hi wP dP:ℤ}
    {T:Tape ES} {v:Bits (n+C.ancillas)} {om:Bool} (q:EQ sg) (tag:ES->PT)
    (hR:∀ s,tag s=.lt->eM Mg q s=some (q,.move .right)) (hL:∀ s,tag s=.gt->eM Mg q s=some (q,.move .left))
    (h:EI C desc p T pos lo hi wP dP v om) (hl:lo<=tgt) (hh:tgt<=hi) (ht:∀ z,lo<=z/\z<=hi->tag (cA T pos z)=pc z tgt) :
    ∃ T',Ri (eM Mg) ⟨q,T⟩ ⟨q,T'⟩ (tgt - pos).natAbs/\EI C desc p T' tgt lo hi wP dP v om/\tag T'.head=.eq:=by
  rcases seekPos (eM Mg) q tag hR hL (tgt - pos).natAbs T pos tgt lo hi rfl h.lp h.ph hl hh ht with ⟨T',hr,hc⟩
  exact ⟨T',hr,h.recen hl hh hc,by rw [← cS T' tgt,hc tgt,ht tgt ⟨hl,hh⟩,pc_eq rfl]⟩
lemma eInv_wr {n:ℕ} {C:Program Nand n} {desc:Word} {p pos lo hi wP dP:ℤ} {T:Tape ES}
    {v v':Bits (n+C.ancillas)} {om om':Bool} (a:ES) (h:EI C desc p T pos lo hi wP dP v om)
    (ht:a.oT=T.head.oT/\a.wT=T.head.wT/\a.dT=T.head.dT/\a.desc=T.head.desc)
    (hw:∀ i:Fin (n+C.ancillas),bOf (if (i.val:ℤ)=pos then a.wire else (cA T pos (i.val:ℤ)).wire)=v' i)
    (hm:∀ z:ℤ,(if z=pos then a.oM else (cA T pos z).oM)=(om' && decide (z=(C.output.val:ℤ)))) :
    EI C desc p (T.write a) pos lo hi wP dP v' om':=by
  refine ⟨h.lp,h.ph,h.l0,h.h0,h.lw,h.wh,h.ld,h.dh,?_,?_,?_,?_,?_⟩
  · intro z hz;rw [cW];by_cases e:z=pos;{ subst z;simpa [cS,ht.1,ht.2.1,ht.2.2.1] using h.tags _ hz };{ rw [if_neg e];exact h.tags z hz }
  · intro z hz;rw [cW,if_neg (by have :=h.lp;have :=h.ph;omega)];exact h.outB z hz
  · intro i;rw [cW];simpa [apply_ite ES.wire] using hw i
  · intro j;rw [cW];by_cases e:p + ↑j=pos;{ have hd:=h.desc j;rw [e,cS] at hd;rw [if_pos e,ht.2.2.2];exact hd };{ rw [if_neg e];exact h.desc j }
  · intro z;rw [cW];simpa [apply_ite ES.oM] using hm z
lemma p25L {sg:ℕ} (Mg:Machine sg) (lo hi:ℤ) :
    ∀ (r:ℕ) (k:ℤ) (T:Tape ES),lo<=k->k<=hi->(k - lo).toNat=r ->
      (∀ z,lo<=z/\z<=hi->(cA T k z).oT=pc z 0)->(∀ z,z<lo\/hi<z->cA T k z=default) ->
      ∃ T',Ri (eM Mg) ⟨.q1,T⟩ ⟨.q3,T'⟩ (2*r+2)/\(∀ z,cA T' lo z=if lo<=z/\z<k then { cA T k z with dT:=.lt } else cA T k z)
  | 0,k,T,_,_,hr,_,hout=>by
    obtain rfl:k=lo:=by omega
    have h1:TM0.step (eM Mg) ⟨.q1,T⟩ = some ⟨.q2,T.move .left⟩ := by simp [TM0.step,eM]
    have hd:(T.move .left).head=default:=by rw [← cS _ (k - 1),cL];exact hout _ (Or.inl (by omega))
    have h2:TM0.step (eM Mg) ⟨.q2,T.move .left⟩ = some ⟨.q3,(T.move .left).move .right⟩ := by simp [TM0.step,eM,hd]
    exact ⟨_,(Ri.st h1 <| Ri.s h2).m (by omega),fun z=>by simp [show ¬(k<=z/\z<k) by omega,Tape.move_left_right]⟩
  | r+1,k,T,hlo,hhi,hr,ho,hout=>by
    let Tm:=T.move .left;let T1:=Tm.write { Tm.head with dT:=.lt }
    have h1:TM0.step (eM Mg) ⟨.q1,T⟩ = some ⟨.q2,Tm⟩ := by simp [TM0.step,eM,Tm]
    have hv:Tm.head.oT≠.unv:=by rw [← cS Tm (k - 1),cL,ho _ ⟨by omega,by omega⟩];exact pc_ne _ _
    have h2:TM0.step (eM Mg) ⟨.q2,Tm⟩ = some ⟨.q1,T1⟩ := by cases ht:Tm.head.oT <;> simp [TM0.step,eM,ht,T1] at hv ⊢
    have hc1:∀ z,cA T1 (k - 1) z=if z=k - 1 then { cA T k z with dT:=.lt } else cA T k z:=by
      intro z;dsimp only [T1,Tm];rw [cW,cL];by_cases e:z=k - 1;{ subst z;rw [if_pos rfl,if_pos rfl,← cS (T.move .left) (k - 1),cL] };{ rw [if_neg e,if_neg e] }
    rcases p25L Mg lo hi r (k - 1) T1 (by omega) (by omega) (by omega) (fun z hz=>by rw [hc1 z];split_ifs <;> exact ho z hz)
        (fun z hz=>by rw [hc1 z,if_neg (by omega)];exact hout z hz) with ⟨T',hr',hc'⟩
    refine ⟨T',(Ri.st h1 <| Ri.st h2 hr').m (by omega),fun z => ?_⟩
    rw [hc' z,hc1 z];by_cases h1':lo<=z/\z<k - 1
    · simp [h1',show lo<=z/\z<k from ⟨h1'.1,by omega⟩,show z≠k - 1 by omega]
    · by_cases e:z=k - 1;{ subst z;simp [h1',show lo<=k - 1/\k - 1<k by omega] };{ simp [h1',e,show ¬(lo<=z/\z<k) by omega] }
lemma p25R {sg:ℕ} (Mg:Machine sg) (lo hi:ℤ) :
    ∀ (r:ℕ) (k:ℤ) (T:Tape ES),lo<=k->k<=hi->(hi - k).toNat=r ->
      (∀ z,lo<=z/\z<=hi->(cA T k z).oT=pc z 0)->(∀ z,z<lo\/hi<z->cA T k z=default) ->
      ∃ T',Ri (eM Mg) ⟨.q4,T⟩ ⟨.q6,T'⟩ (2*r+2)/\(∀ z,cA T' hi z=if k<z/\z<=hi then { cA T k z with dT:=.gt } else cA T k z)
  | 0,k,T,_,_,hr,_,hout=>by
    obtain rfl:k=hi:=by omega
    have h1:TM0.step (eM Mg) ⟨.q4,T⟩ = some ⟨.q5,T.move .right⟩ := by simp [TM0.step,eM]
    have hd:(T.move .right).head=default:=by rw [← cS _ (k+1),cR];exact hout _ (Or.inr (by omega))
    have h2:TM0.step (eM Mg) ⟨.q5,T.move .right⟩ = some ⟨.q6,(T.move .right).move .left⟩ := by simp [TM0.step,eM,hd]
    exact ⟨_,(Ri.st h1 <| Ri.s h2).m (by omega),fun z=>by simp [show ¬(k<z/\z<=k) by omega,Tape.move_right_left]⟩
  | r+1,k,T,hlo,hhi,hr,ho,hout=>by
    let Tm:=T.move .right;let T1:=Tm.write { Tm.head with dT:=.gt }
    have h1:TM0.step (eM Mg) ⟨.q4,T⟩ = some ⟨.q5,Tm⟩ := by simp [TM0.step,eM,Tm]
    have hv:Tm.head.oT≠.unv:=by rw [← cS Tm (k+1),cR,ho _ ⟨by omega,by omega⟩];exact pc_ne _ _
    have h2:TM0.step (eM Mg) ⟨.q5,Tm⟩ = some ⟨.q4,T1⟩ := by cases ht:Tm.head.oT <;> simp [TM0.step,eM,ht,T1] at hv ⊢
    have hc1:∀ z,cA T1 (k+1) z=if z=k+1 then { cA T k z with dT:=.gt } else cA T k z:=by
      intro z;dsimp only [T1,Tm];rw [cW,cR];by_cases e:z=k+1;{ subst z;rw [if_pos rfl,if_pos rfl,← cS (T.move .right) (k+1),cR] };{ rw [if_neg e,if_neg e] }
    rcases p25R Mg lo hi r (k+1) T1 (by omega) (by omega) (by omega) (fun z hz=>by rw [hc1 z];split_ifs <;> exact ho z hz)
        (fun z hz=>by rw [hc1 z,if_neg (by omega)];exact hout z hz) with ⟨T',hr',hc'⟩
    refine ⟨T',(Ri.st h1 <| Ri.st h2 hr').m (by omega),fun z => ?_⟩
    rw [hc' z,hc1 z];by_cases h1':k+1<z/\z<=hi
    · simp [h1',show k<z/\z<=hi from ⟨by omega,h1'.2⟩,show z≠k+1 by omega]
    · by_cases e:z=k+1;{ subst z;simp [h1',show k<k+1/\k+1<=hi by omega] };{ simp [h1',e,show ¬(k<z/\z<=hi) by omega] }
lemma p25_r {sg:ℕ} (Mg:Machine sg) (x:Word) (C:Program Nand x.length) (desc:Word)
    (T:Tape ES) (p lo hi:ℤ) (zT:Tape (OB)) (hg:GI x T p lo hi zT) (hr:zT.right₀ = ListBlank.mk (desc.map some)) :
    ∃ T',Ri (eM Mg) ⟨.q0,T⟩ ⟨.s0 .wO,T'⟩ (4*(hi - lo).toNat+10)/\EI C desc p T' p lo hi 0 p (initial x C.ancillas) false:=by
  let T1:=T.write { T.head with dT:=.eq }
  have h1:TM0.step (eM Mg) ⟨.q0,T⟩ = some ⟨.q1,T1⟩ := by simp [TM0.step,eM,T1]
  have hc1:∀ z,cA T1 p z=if z=p then { cA T p z with dT:=.eq } else cA T p z:=by
    intro z;dsimp only [T1];rw [cW];by_cases e:z=p;{ subst z;simp [cS] };{ simp [e] }
  rcases p25L Mg lo hi (p - lo).toNat p T1 hg.lp hg.ph rfl (fun z hz=>by rw [hc1 z];split_ifs <;> exact (hg.oT z hz).1)
      (fun z hz=>by rw [hc1 z,if_neg (by have :=hg.lp;have :=hg.ph;omega)];exact hg.outB z hz) with ⟨T2,hL,hc2⟩
  have hd2:∀ z,lo<=z/\z<=p->(cA T2 lo z).dT=pc z p:=by
    intro z hz;rw [hc2 z,hc1 z]
    by_cases hlt:z<p
    · simp [show lo<=z/\z<p from ⟨hz.1,hlt⟩,pc_lt hlt]
    · have hzp:z=p:=(by omega);subst z;simp [show ¬(lo<=p/\p<p) by omega,pc_eq rfl]
  rcases seekPos (eM Mg) .q3 ES.dT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h])
      (p - lo).natAbs T2 lo p lo p rfl le_rfl hg.lp hg.lp le_rfl hd2 with ⟨T3,hb1,hc3⟩
  have hh3:T3.head.dT=.eq:=by rw [← cS T3 p,hc3 p,hd2 p ⟨hg.lp,le_rfl⟩,pc_eq rfl]
  have h3:TM0.step (eM Mg) ⟨.q3,T3⟩ = some ⟨.q4,T3⟩ := by simp [TM0.step,eM,hh3]
  rcases p25R Mg lo hi (hi - p).toNat p T3 hg.lp hg.ph rfl
      (fun z hz=>by rw [hc3 z,hc2 z,hc1 z];split_ifs <;> exact (hg.oT z hz).1)
      (fun z hz=>by rw [hc3 z,hc2 z,hc1 z];simp [show ¬(lo<=z/\z<p) by have :=hg.ph;omega,show z≠p by have :=hg.lp;have :=hg.ph;omega,hg.outB z hz]) with ⟨T4,hR,hc4⟩
  have hf4:∀ z,(cA T4 hi z).wire=(cA T p z).wire/\(cA T4 hi z).desc=(cA T p z).desc/\(cA T4 hi z).oM=(cA T p z).oM:=by
    intro z;rw [hc4 z,hc3 z,hc2 z,hc1 z];split_ifs <;> exact ⟨rfl,rfl,rfl⟩
  have hinv4:EI C desc p T4 hi lo hi 0 p (initial x C.ancillas) false:=by
    refine ⟨by have :=hg.lp;have :=hg.ph;omega,le_rfl,hg.l0,hg.h0,hg.l0,hg.h0,hg.lp,hg.ph,?_,?_,?_,?_,?_⟩
    · intro z hz;rw [hc4 z,hc3 z,hc2 z,hc1 z];have ho:=hg.oT z hz
      by_cases hlt:z<p
      · simp [show ¬(p<z/\z<=hi) by omega,show lo<=z/\z<p from ⟨hz.1,hlt⟩,show z≠p by omega,ho.1,ho.2,pc_lt hlt]
      · by_cases e:z=p
        · subst z;simp [show ¬(p<p/\p<=hi) by omega,show ¬(lo<=p/\p<p) by omega,ho.1,ho.2,pc_eq rfl]
        · simp [show p<z/\z<=hi from ⟨by omega,hz.2⟩,show ¬(lo<=z/\z<p) by omega,e,ho.1,ho.2,pc_gt (by omega:p<z)]
    · intro z hz;rw [hc4 z,hc3 z,hc2 z,hc1 z]
      simp [show ¬(p<z/\z<=hi) by have :=hg.lp;omega,show ¬(lo<=z/\z<p) by have :=hg.ph;omega,show z≠p by have :=hg.lp;have :=hg.ph;omega,hg.outB z hz]
    · intro i;rw [(hf4 _).1,hg.wire];unfold initial
      by_cases hlt:i.val<x.length
      · simp [show 0<=(i.val:ℤ)/\(i.val:ℤ).toNat<x.length from ⟨by omega,by simpa using hlt⟩,hlt,bOf_some,Int.toNat_natCast]
      · simp [show ¬(0<=(i.val:ℤ)/\(i.val:ℤ).toNat<x.length) by omega,hlt,bOf]
    · intro j;rw [(hf4 _).2.1,show (cA T p (p + ↑j)).desc=(T.map dM).nth (j:ℤ) by rw [t_map];simp [cA,dM],hg.desc,← Tape.right₀_nth,hr]
    · intro z;rw [(hf4 z).2.2,hg.oM];rfl
  rcases seekE .q6 ES.dT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h]) hinv4 hg.lp hg.ph (fun z hz=>(hinv4.tags z hz).2.2) with ⟨T5,hb2,hi5,hh5⟩
  have h5:TM0.step (eM Mg) ⟨.q6,T5⟩ = some ⟨.s0 .wO,T5⟩ := by simp [TM0.step,eM,hh5]
  exact ⟨T5,(Ri.st h1 <| hL.t hb1 |>.t (Ri.st h3 <| hR.t hb2 |>.t (Ri.s h5))).m (by have :=hg.lp;have :=hg.ph;omega),hi5⟩
lemma eInv_aD {n:ℕ} {C:Program Nand n} {desc:Word} {p lo hi wP dP:ℤ} {T:Tape ES} {v:Bits (n+C.ancillas)} {om:Bool}
    (h:EI C desc p T dP lo hi wP dP v om) :
    let T2:=(T.write { T.head with dT:=.lt }).move .right
    EI C desc p (T2.write (advD T2.head)) (dP+1) lo (max hi (dP+1)) wP (dP+1) v om:=by
  intro T2
  have hc2:∀ z,cA T2 (dP+1) z=if z=dP then { cA T dP z with dT:=.lt } else cA T dP z:=by
    intro z;dsimp only [T2];rw [cR,cW];by_cases e:z=dP;{ subst z;simp [cS] };{ simp [e] }
  have hs2:T2.head=cA T dP (dP+1):=by rw [← cS T2 (dP+1),hc2,if_neg (by omega)]
  have hc3:∀ z,cA (T2.write (advD T2.head)) (dP+1) z=if z=dP+1 then advD (cA T dP z) else if z=dP then { cA T dP z with dT:=.lt } else cA T dP z:=by
    intro z;rw [cW,hc2 z];by_cases e:z=dP+1;{ subst z;simp [hs2] };{ simp [e] }
  have hf:∀ z,let x:=cA (T2.write (advD T2.head)) (dP+1) z;x.wire=(cA T dP z).wire/\x.desc=(cA T dP z).desc/\x.oM=(cA T dP z).oM:=by
    intro z;rw [hc3 z];split_ifs;exact advD_f _;exact ⟨rfl,rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩
  refine ⟨by have :=h.ld;omega,le_max_right _ _,h.l0,le_trans h.h0 (le_max_left _ _),h.lw,le_trans h.wh (le_max_left _ _),by have :=h.ld;omega,le_max_right _ _,
    ?_,fun z hz=>by rw [hc3 z,if_neg (by have :=h.ld;have :=h.dh;omega),if_neg (by have :=h.ld;have :=h.dh;omega)];exact h.outB z (by omega),
    fun i=>by rw [(hf _).1];exact h.wire i,fun j=>by rw [(hf _).2.1];exact h.desc j,fun z=>by rw [(hf z).2.2];exact h.oM z⟩
  intro z hz;rw [hc3 z]
  by_cases hz1:z=dP+1
  · subst z;rw [if_pos rfl]
    by_cases hlt:dP<hi
    · have ht:=h.tags (dP+1) ⟨by have :=h.ld;omega,by omega⟩;simp [advD,ht.1,pc_ne,ht.2.1,pc_eq rfl]
    · have hd:=h.outB (dP+1) (Or.inr (by omega))
      simp [advD,hd,pc_gt (by have :=h.h0;have :=h.dh;omega:0<dP+1),pc_gt (by have :=h.wh;have :=h.dh;omega:wP<dP+1),pc_eq rfl]
  · rw [if_neg hz1];by_cases hz0:z=dP
    · subst z;have ht:=h.tags dP ⟨h.ld,h.dh⟩;simp [ht.1,ht.2.1,pc_lt (by omega:dP<dP+1)]
    · rw [if_neg hz0];have ht:=h.tags z ⟨hz.1,by have :=h.dh;omega⟩;refine ⟨ht.1,ht.2.1,?_⟩;rw [ht.2.2]
      by_cases hlt:z<dP;{ rw [pc_lt hlt,pc_lt (by omega)] };{ rw [pc_gt (by omega),pc_gt (by omega)] }
lemma eInv_aW {n:ℕ} {C:Program Nand n} {desc:Word} {p lo hi wP dP:ℤ} {T:Tape ES} {v:Bits (n+C.ancillas)} {om:Bool}
    (h:EI C desc p T wP lo hi wP dP v om) :
    let T2:=(T.write { T.head with wT:=.lt }).move .right
    EI C desc p (T2.write (advW T2.head)) (wP+1) lo (max hi (wP+1)) (wP+1) dP v om:=by
  intro T2
  have hc2:∀ z,cA T2 (wP+1) z=if z=wP then { cA T wP z with wT:=.lt } else cA T wP z:=by
    intro z;dsimp only [T2];rw [cR,cW];by_cases e:z=wP;{ subst z;simp [cS] };{ simp [e] }
  have hs2:T2.head=cA T wP (wP+1):=by rw [← cS T2 (wP+1),hc2,if_neg (by omega)]
  have hc3:∀ z,cA (T2.write (advW T2.head)) (wP+1) z=if z=wP+1 then advW (cA T wP z) else if z=wP then { cA T wP z with wT:=.lt } else cA T wP z:=by
    intro z;rw [cW,hc2 z];by_cases e:z=wP+1;{ subst z;simp [hs2] };{ simp [e] }
  have hf:∀ z,let x:=cA (T2.write (advW T2.head)) (wP+1) z;x.wire=(cA T wP z).wire/\x.desc=(cA T wP z).desc/\x.oM=(cA T wP z).oM:=by
    intro z;rw [hc3 z];split_ifs;exact advW_f _;exact ⟨rfl,rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩
  refine ⟨by have :=h.lw;omega,le_max_right _ _,h.l0,le_trans h.h0 (le_max_left _ _),by have :=h.lw;omega,le_max_right _ _,h.ld,le_trans h.dh (le_max_left _ _),
    ?_,fun z hz=>by rw [hc3 z,if_neg (by have :=h.lw;have :=h.wh;omega),if_neg (by have :=h.lw;have :=h.wh;omega)];exact h.outB z (by omega),
    fun i=>by rw [(hf _).1];exact h.wire i,fun j=>by rw [(hf _).2.1];exact h.desc j,fun z=>by rw [(hf z).2.2];exact h.oM z⟩
  intro z hz;rw [hc3 z]
  by_cases hz1:z=wP+1
  · subst z;rw [if_pos rfl]
    by_cases hlt:wP<hi
    · have ht:=h.tags (wP+1) ⟨by have :=h.lw;omega,by omega⟩;simp [advW,ht.1,pc_ne,ht.2.2,pc_eq rfl]
    · have hd:=h.outB (wP+1) (Or.inr (by omega))
      simp [advW,hd,pc_gt (by have :=h.h0;have :=h.wh;omega:0<wP+1),pc_gt (by have :=h.dh;have :=h.wh;omega:dP<wP+1),pc_eq rfl]
  · rw [if_neg hz1];by_cases hz0:z=wP
    · subst z;have ht:=h.tags wP ⟨h.lw,h.wh⟩;simp [ht.1,ht.2.2,pc_lt (by omega:wP<wP+1)]
    · rw [if_neg hz0];have ht:=h.tags z ⟨hz.1,by have :=h.wh;omega⟩;refine ⟨ht.1,?_,ht.2.2⟩;rw [ht.2.1]
      by_cases hlt:z<wP;{ rw [pc_lt hlt,pc_lt (by omega)] };{ rw [pc_gt (by omega),pc_gt (by omega)] }
lemma skipF {sg:ℕ} (Mg:Machine sg) {n:ℕ} {C:Program Nand n} {p:ℤ} (sc:SC) (pref suff:Word) (m:ℕ) :
    ∀ (r k:ℕ) (T:Tape ES) (lo hi wP:ℤ) (v:Bits (n+C.ancillas)) (om:Bool),k+r=m ->
      EI C (pref ++ field m ++ suff) p T (p+(pref.length+k:ℕ)) lo hi wP (p+(pref.length+k:ℕ)) v om ->
      ∃ T' hi',Ri (eM Mg) ⟨.s0 sc,T⟩ ⟨scN sc,T'⟩ (3*(r+1)) /\
        EI C (pref ++ field m ++ suff) p T' (p+(pref.length+m + 1:ℕ)) lo hi' wP (p+(pref.length+m + 1:ℕ)) v om/\hi'<=max hi (p+(pref.length+m + 1:ℕ))
  | 0,k,T,lo,hi,wP,v,om,hkr,hi0=>by
    obtain rfl:k=m:=by omega
    have hh:T.head.desc=some false:=by rw [← cS T _,hi0.desc,lb_fF]
    let T1:=T.write { T.head with dT:=.lt };let T2:=T1.move .right
    have h1:TM0.step (eM Mg) ⟨.s0 sc,T⟩ = some ⟨.s1 sc false,T1⟩ := by simp [TM0.step,eM,hh,T1]
    have h2:TM0.step (eM Mg) ⟨.s1 sc false,T1⟩ = some ⟨.s2 sc false,T2⟩ := by simp [TM0.step,eM,T2]
    have h3:TM0.step (eM Mg) ⟨.s2 sc false,T2⟩ = some ⟨scN sc,T2.write (advD T2.head)⟩ := by simp [TM0.step,eM]
    have hi1:=eInv_aD hi0;dsimp only at hi1;rw [show p+((pref.length+k:ℕ):ℤ)+1=p+((pref.length+k + 1:ℕ):ℤ) by omega] at hi1
    exact ⟨_,_,(Ri.st h1 <| Ri.st h2 <| Ri.s h3).m (by omega),hi1,le_rfl⟩
  | r+1,k,T,lo,hi,wP,v,om,hkr,hi0=>by
    have hh:T.head.desc=some true:=by rw [← cS T _,hi0.desc,lb_fT pref suff m k (by omega)]
    let T1:=T.write { T.head with dT:=.lt };let T2:=T1.move .right
    have h1:TM0.step (eM Mg) ⟨.s0 sc,T⟩ = some ⟨.s1 sc true,T1⟩ := by simp [TM0.step,eM,hh,T1]
    have h2:TM0.step (eM Mg) ⟨.s1 sc true,T1⟩ = some ⟨.s2 sc true,T2⟩ := by simp [TM0.step,eM,T2]
    have h3:TM0.step (eM Mg) ⟨.s2 sc true,T2⟩ = some ⟨.s0 sc,T2.write (advD T2.head)⟩ := by simp [TM0.step,eM]
    have hi1:=eInv_aD hi0;dsimp only at hi1;rw [show p+((pref.length+k:ℕ):ℤ)+1=p+((pref.length+(k+1):ℕ):ℤ) by omega] at hi1
    rcases skipF Mg sc pref suff m r (k+1) _ lo _ wP v om (by omega) hi1 with ⟨T',hi',hr,hi2,hhi'⟩
    exact ⟨T',hi',(Ri.st h1 <| Ri.st h2 <| Ri.st h3 hr).m (by omega),hi2,by omega⟩
lemma walkF {sg:ℕ} (Mg:Machine sg) {n:ℕ} {C:Program Nand n} {p:ℤ} (wc:WC) (pref suff:Word) (m B:ℕ) :
    ∀ (r k:ℕ) (T:Tape ES) (lo hi:ℤ) (v:Bits (n+C.ancillas)) (om:Bool),k+r=m ->
      max hi (max (m:ℤ) (p+(pref.length+m + 1:ℕ))) - lo<=(B:ℤ) ->
      EI C (pref ++ field m ++ suff) p T (p+(pref.length+k:ℕ)) lo hi (k:ℤ) (p+(pref.length+k:ℕ)) v om ->
      ∃ T' hi',Ri (eM Mg) ⟨.w0 wc,T⟩ ⟨.w7 wc,T'⟩ ((r+1)*(2*B+8)) /\
        EI C (pref ++ field m ++ suff) p T' (m:ℤ) lo hi' (m:ℤ) (p+(pref.length+m + 1:ℕ)) v om /\
        hi'<=max hi (max (m:ℤ) (p+(pref.length+m + 1:ℕ)))
  | 0,k,T,lo,hi,v,om,hkr,hB,hi0=>by
    obtain rfl:k=m:=by omega
    have hh:T.head.desc=some false:=by rw [← cS T _,hi0.desc,lb_fF]
    let T1:=T.write { T.head with dT:=.lt };let T2:=T1.move .right
    have h1:TM0.step (eM Mg) ⟨.w0 wc,T⟩ = some ⟨.w1 wc false,T1⟩ := by simp [TM0.step,eM,hh,T1]
    have h2:TM0.step (eM Mg) ⟨.w1 wc false,T1⟩ = some ⟨.w2 wc false,T2⟩ := by simp [TM0.step,eM,T2]
    have h3:TM0.step (eM Mg) ⟨.w2 wc false,T2⟩ = some ⟨.w3 wc false,T2.write (advD T2.head)⟩ := by simp [TM0.step,eM]
    have hi1:=eInv_aD hi0;dsimp only at hi1;rw [show p+((pref.length+k:ℕ):ℤ)+1=p+((pref.length+k + 1:ℕ):ℤ) by omega] at hi1
    rcases seekE (.w3 wc false) ES.wT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h]) hi1 hi1.lw hi1.wh (fun z hz=>(hi1.tags z hz).2.1) with ⟨T3,hsW,hi3,hh3⟩
    have h4:TM0.step (eM Mg) ⟨.w3 wc false,T3⟩ = some ⟨.w7 wc,T3⟩ := by simp [TM0.step,eM,hh3]
    have hd:((k:ℤ) - (p+((pref.length+k + 1:ℕ):ℤ))).natAbs<=B:=by have :=hi1.lp;have :=hi1.ph;have :=hi1.lw;have :=hi1.wh;omega
    exact ⟨T3,_,(Ri.st h1 <| Ri.st h2 <| Ri.st h3 <| hsW.t (Ri.s h4)).m (by omega),hi3,by omega⟩
  | r+1,k,T,lo,hi,v,om,hkr,hB,hi0=>by
    have hh:T.head.desc=some true:=by rw [← cS T _,hi0.desc,lb_fT pref suff m k (by omega)]
    let T1:=T.write { T.head with dT:=.lt };let T2:=T1.move .right
    have h1:TM0.step (eM Mg) ⟨.w0 wc,T⟩ = some ⟨.w1 wc true,T1⟩ := by simp [TM0.step,eM,hh,T1]
    have h2:TM0.step (eM Mg) ⟨.w1 wc true,T1⟩ = some ⟨.w2 wc true,T2⟩ := by simp [TM0.step,eM,T2]
    have h3:TM0.step (eM Mg) ⟨.w2 wc true,T2⟩ = some ⟨.w3 wc true,T2.write (advD T2.head)⟩ := by simp [TM0.step,eM]
    have hi1:=eInv_aD hi0;dsimp only at hi1;rw [show p+((pref.length+k:ℕ):ℤ)+1=p+((pref.length+(k+1):ℕ):ℤ) by omega] at hi1
    rcases seekE (.w3 wc true) ES.wT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h]) hi1 hi1.lw hi1.wh (fun z hz=>(hi1.tags z hz).2.1) with ⟨T3,hsW,hi3,hh3⟩
    let T4:=T3.write { T3.head with wT:=.lt };let T5:=T4.move .right
    have h4:TM0.step (eM Mg) ⟨.w3 wc true,T3⟩ = some ⟨.w4 wc,T4⟩ := by simp [TM0.step,eM,hh3,T4]
    have h5:TM0.step (eM Mg) ⟨.w4 wc,T4⟩ = some ⟨.w5 wc,T5⟩ := by simp [TM0.step,eM,T5]
    have h6:TM0.step (eM Mg) ⟨.w5 wc,T5⟩ = some ⟨.w6 wc,T5.write (advW T5.head)⟩ := by simp [TM0.step,eM]
    have hi4:=eInv_aW hi3;dsimp only at hi4;rw [show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega] at hi4
    rcases seekE (.w6 wc) ES.dT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h]) hi4 hi4.ld hi4.dh (fun z hz=>(hi4.tags z hz).2.2) with ⟨T6,hsD,hi6,hh6⟩
    have h7:TM0.step (eM Mg) ⟨.w6 wc,T6⟩ = some ⟨.w0 wc,T6⟩ := by simp [TM0.step,eM,hh6]
    rcases walkF Mg wc pref suff m B r (k+1) T6 lo _ v om (by omega) (by omega) hi6 with ⟨T',hi',hrec,hiF,hhi'⟩
    have hd1:((k:ℤ) - (p+((pref.length+(k+1):ℕ):ℤ))).natAbs<=B:=by have :=hi1.lp;have :=hi1.ph;have :=hi1.lw;have :=hi1.wh;omega
    have hd2:((p+((pref.length+(k+1):ℕ):ℤ)) - ((k+1:ℕ):ℤ)).natAbs<=B:=by have :=hi4.lp;have :=hi4.ph;have :=hi4.ld;have :=hi4.dh;omega
    refine ⟨T',hi',(Ri.st h1 <| Ri.st h2 <| Ri.st h3 <| hsW.t <| Ri.st h4 <| Ri.st h5 <| Ri.st h6 <| hsD.t <| Ri.st h7 hrec).m ?_,hiF,by omega⟩
    have :(r+1 + 1)*(2*B+8)=(2*B+8)+(r+1)*(2*B+8):=by ring
    omega
lemma rwL_l {sg:ℕ} (Mg:Machine sg) (rc:RC) (lo hi:ℤ) :
    ∀ (k:ℕ) (T:Tape ES),lo<=0->(k:ℤ)<=hi->(∀ z,lo<=z/\z<=hi->(cA T (k:ℤ) z).oT=pc z 0) ->
      ∃ T',Ri (eM Mg) ⟨.r0 rc,T⟩ ⟨.r2 rc,T'⟩ (2*k+1) /\
        (∀ z,cA T' 0 z=if z=0 then { cA T (k:ℤ) z with wT:=.eq } else if 0<z/\z<=(k:ℤ) then { cA T (k:ℤ) z with wT:=.gt } else cA T (k:ℤ) z)
  | 0,T,hlo,hhi,ho=>by
    have hh:T.head.oT=.eq:=by rw [← cS T 0];simpa [pc_eq rfl] using ho 0 ⟨hlo,by simpa using hhi⟩
    let T1:=T.write { T.head with wT:=.eq }
    refine ⟨T1,Ri.s (by simp [TM0.step,eM,hh,T1]),fun z => ?_⟩
    dsimp only [T1];rw [cW];by_cases e:z=0;{ subst z;simp [cS] };{ simp [e,show ¬(0<z/\z<=(0:ℤ)) by omega] }
  | k+1,T,hlo,hhi,ho=>by
    have hh:T.head.oT=.gt:=by rw [← cS T ((k+1:ℕ):ℤ),ho _ ⟨by omega,hhi⟩,pc_gt (by omega)]
    let T1:=T.write { T.head with wT:=.gt }
    have h1:TM0.step (eM Mg) ⟨.r0 rc,T⟩ = some ⟨.r1 rc,T1⟩ := by simp [TM0.step,eM,hh,T1]
    have h2:TM0.step (eM Mg) ⟨.r1 rc,T1⟩ = some ⟨.r0 rc,T1.move .left⟩ := by simp [TM0.step,eM]
    have hc1:∀ z,cA (T1.move .left) (k:ℤ) z=if z=((k+1:ℕ):ℤ) then { cA T ((k+1:ℕ):ℤ) z with wT:=.gt } else cA T ((k+1:ℕ):ℤ) z:=by
      intro z;dsimp only [T1];rw [show (k:ℤ)=((k+1:ℕ):ℤ) - 1 by omega,cL,cW]
      by_cases e:z=((k+1:ℕ):ℤ);{ subst z;simp [cS] };{ rw [if_neg e,if_neg e] }
    rcases rwL_l Mg rc lo hi k (T1.move .left) hlo (by omega) (fun z hz=>by rw [hc1 z];split_ifs <;> exact ho z hz) with ⟨T',hr,hc'⟩
    refine ⟨T',(Ri.st h1 <| Ri.st h2 hr).m (by omega),fun z => ?_⟩
    rw [hc' z,hc1 z];by_cases hz0:z=0
    · subst z;simp [show (0:ℤ)≠(k:ℤ)+1 by omega]
    · by_cases hzk:z=((k+1:ℕ):ℤ)
      · subst z;simp [hz0,show ¬(0<(k:ℤ)+1/\(k:ℤ)+1<=(k:ℤ)) by omega,show 0<(k:ℤ)+1/\(k:ℤ)+1<=(k:ℤ)+1 from ⟨by omega,le_rfl⟩]
      · simp [hz0,show z≠(k:ℤ)+1 by omega,show (0<z/\z<=(k:ℤ))↔(0<z/\z<=(k:ℤ)+1) by omega]
lemma resetW {sg:ℕ} (Mg:Machine sg) {n:ℕ} {C:Program Nand n} {desc:Word} {p lo hi dP:ℤ}
    (rc:RC) {T:Tape ES} (m:ℕ) {v:Bits (n+C.ancillas)} {om:Bool} (h:EI C desc p T (m:ℤ) lo hi (m:ℤ) dP v om) :
    ∃ T',Ri (eM Mg) ⟨.r0 rc,T⟩ ⟨rcN rc,T'⟩
      (2*m+(hi - lo).toNat+2)/\EI C desc p T' dP lo hi 0 dP v om:=by
  rcases rwL_l Mg rc lo hi m T h.l0 h.wh (fun z hz=>(h.tags z hz).1) with ⟨T1,hrw,hc1⟩
  have hf1:∀ z,(cA T1 0 z).wire=(cA T (m:ℤ) z).wire/\(cA T1 0 z).desc=(cA T (m:ℤ) z).desc/\(cA T1 0 z).oM=(cA T (m:ℤ) z).oM:=by
    intro z;rw [hc1 z];split_ifs <;> exact ⟨rfl,rfl,rfl⟩
  have hi1:EI C desc p T1 0 lo hi 0 dP v om:=by
    refine ⟨h.l0,h.h0,h.l0,h.h0,h.l0,h.h0,h.ld,h.dh,?_,
      fun z hz=>by rw [hc1 z];simp [show z≠0 by have :=h.l0;have :=h.h0;omega,show ¬(0<z/\z<=(m:ℤ)) by have :=h.l0;have :=h.wh;omega,h.outB z hz],
      fun i=>by rw [(hf1 _).1];exact h.wire i,fun j=>by rw [(hf1 _).2.1];exact h.desc j,fun z=>by rw [(hf1 z).2.2];exact h.oM z⟩
    intro z hz;rw [hc1 z];have ht:=h.tags z hz
    by_cases hz0:z=0
    · subst z;simp [ht.1,ht.2.2,pc_eq rfl]
    · by_cases hp:0<z/\z<=(m:ℤ)
      · simp [hz0,hp,ht.1,ht.2.2,pc_gt hp.1]
      · simp only [hz0,hp,↓reduceIte,ht.1,ht.2.2,true_and,and_true];rw [ht.2.1]
        by_cases hl:z<0;{ rw [pc_lt (by omega:z<(m:ℤ)),pc_lt hl] };{ rw [pc_gt (by omega:(m:ℤ)<z),pc_gt (by omega)] }
  rcases seekE (.r2 rc) ES.dT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h]) hi1 hi1.ld hi1.dh (fun z hz=>(hi1.tags z hz).2.2) with ⟨T2,hs,hi2,hh2⟩
  have hst:TM0.step (eM Mg) ⟨.r2 rc,T2⟩ = some ⟨rcN rc,T2⟩ := by simp [TM0.step,eM,hh2]
  exact ⟨T2,(hrw.t hs |>.t (Ri.s hst)).m (by have :=hi1.l0;have :=hi1.h0;have :=hi1.ld;have :=hi1.dh;omega),hi2⟩
lemma runGates {sg:ℕ} (Mg:Machine sg) {n:ℕ} (C:Program Nand n) (p:ℤ) (B:ℕ) :
    ∀ (gs:List (Nand (n+C.ancillas))) (pref:Word) (T:Tape ES) (lo hi:ℤ) (v:Bits (n+C.ancillas)),
      let desc:=pref ++ gs.flatMap Nand.code
      max hi (max ((n+C.ancillas:ℕ):ℤ) (p+(desc.length:ℤ))) - lo<=(B:ℤ) ->
      EI C desc p T (p+(pref.length:ℕ)) lo hi 0 (p+(pref.length:ℕ)) v true ->
      ∃ T' hi',Ri (eM Mg) ⟨.gL,T⟩ ⟨.f0,T'⟩ (gs.length*(3*(n+C.ancillas)*(2*B+8)+6*(n+C.ancillas)+3*B+12)+1) /\
        EI C desc p T' (p+(desc.length:ℕ)) lo hi' 0 (p+(desc.length:ℕ)) (runNand gs v) true /\
        hi'<=max hi (max ((n+C.ancillas:ℕ):ℤ) (p+(desc.length:ℤ)))
  | [],pref,T,lo,hi,v,_,hi0=>by
    have hd:pref ++ ([]:List (Nand (n+C.ancillas))).flatMap Nand.code=pref:=by simp
    have hh:T.head.desc=none:=by rw [← cS T _,hi0.desc];simpa [hd] using lb_e pref
    exact ⟨T,hi,(Ri.s (by simp [TM0.step,eM,hh])).m (by omega),by simpa [runNand,hd] using hi0,le_max_left _ _⟩
  | g :: gs,pref,T,lo,hi,v,hB,hi0=>by
    let sA:=field g.b.val ++ field g.dst.val ++ gs.flatMap Nand.code
    let sB:=field g.dst.val ++ gs.flatMap Nand.code;let sD:=gs.flatMap Nand.code
    have hdt:pref ++ (g :: gs).flatMap Nand.code=pref ++ false :: (field g.a.val ++ sA):=by simp [sA,Nand.code,field,laA]
    have hh0:T.head.desc=some false:=by rw [← cS T _,hi0.desc,hdt];exact lb_c pref _ false
    let T1:=T.write { T.head with dT:=.lt };let T2:=T1.move .right;let T3:=T2.write (advD T2.head)
    have hs1:TM0.step (eM Mg) ⟨.gL,T⟩ = some ⟨.gS,T1⟩ := by simp [TM0.step,eM,hh0,T1]
    have hs2:TM0.step (eM Mg) ⟨.gS,T1⟩ = some ⟨.gLn,T2⟩ := by simp [TM0.step,eM,T2]
    have hs3:TM0.step (eM Mg) ⟨.gLn,T2⟩ = some ⟨.w0 .rA,T3⟩ := by simp [TM0.step,eM,T3]
    have hi1:EI C (pref ++ (g :: gs).flatMap Nand.code) p T3 (p+(pref.length:ℕ)+1) lo (max hi (p+(pref.length:ℕ)+1)) 0 (p+(pref.length:ℕ)+1) v true:=eInv_aD hi0
    let p1:=pref ++ [false];have hd1:pref ++ (g :: gs).flatMap Nand.code=p1 ++ field g.a.val ++ sA:=by rw [hdt];simp [p1,laA]
    have hl1:p1.length=pref.length+1:=by simp [p1]
    rw [show p+(pref.length:ℤ)+1=p+((p1.length+0:ℕ):ℤ) by omega,hd1] at hi1
    have hla:p1.length+g.a.val+1<=(pref ++ (g :: gs).flatMap Nand.code).length:=by rw [hd1];simp only [length_append,fldL];omega
    have ha_lt:=g.a.isLt;have hb_lt:=g.b.isLt;have hd_lt:=g.dst.isLt
    let H:=max hi (max ((n+C.ancillas:ℕ):ℤ) (p+((pref ++ (g :: gs).flatMap Nand.code).length:ℤ)))
    have hHB:H - lo<=(B:ℤ):=hB
    have hhiH:hi<=H:=le_max_left _ _
    rcases walkF Mg (p:=p) .rA p1 sA g.a.val B g.a.val 0 T3 lo _ v true (by omega) (by dsimp only [H] at hHB;omega) hi1 with ⟨Ta,hia,hwA,hiaI,hhia⟩
    have hhiaH:hia<=H:=by dsimp only [H] at *;omega
    clear hhia
    rw [← hd1] at hiaI
    let vA:=blOf Ta.head.wire
    have hrA:TM0.step (eM Mg) ⟨.w7 .rA,Ta⟩ = some ⟨.r0 (.wB vA),Ta⟩ := by simp [TM0.step,eM,vA]
    rcases resetW Mg (.wB vA) g.a.val hiaI with ⟨Ta2,hreA,hia2⟩
    let p2:=p1 ++ field g.a.val;have hd2:pref ++ (g :: gs).flatMap Nand.code=p2 ++ field g.b.val ++ sB:=by rw [hd1];simp [p2,sA,sB,laA]
    have hl2:p2.length=p1.length+g.a.val+1:=by simp [p2,field];omega
    rw [show p1.length+g.a.val+1=p2.length+0 by omega,hd2] at hia2
    have hlb:p2.length+g.b.val+1<=(pref ++ (g :: gs).flatMap Nand.code).length:=by rw [hd2];simp only [length_append,fldL];omega
    rcases walkF Mg (p:=p) (.rB vA) p2 sB g.b.val B g.b.val 0 Ta2 lo hia v true (by omega) (by dsimp only [H] at hHB hhiaH;omega) hia2 with ⟨Tb,hib,hwB,hibI,hhib⟩
    have hhibH:hib<=H:=by dsimp only [H] at *;omega
    clear hhib
    rw [← hd2] at hibI
    let vB:=blOf Tb.head.wire;let vO := !(vA && vB)
    have hrB:TM0.step (eM Mg) ⟨.w7 (.rB vA),Tb⟩ = some ⟨.r0 (.wD vO),Tb⟩ := by simp [TM0.step,eM,vB,vO]
    rcases resetW Mg (.wD vO) g.b.val hibI with ⟨Tb2,hreB,hib2⟩
    let p3:=p2 ++ field g.b.val;have hd3:pref ++ (g :: gs).flatMap Nand.code=p3 ++ field g.dst.val ++ sD:=by rw [hd2];simp [p3,sB,sD,laA]
    have hl3:p3.length=p2.length+g.b.val+1:=by simp [p3,field];omega
    rw [show p2.length+g.b.val+1=p3.length+0 by omega,hd3] at hib2
    have hld:p3.length+g.dst.val+1<=(pref ++ (g :: gs).flatMap Nand.code).length:=by rw [hd3];simp only [length_append,fldL];omega
    rcases walkF Mg (p:=p) (.wD vO) p3 sD g.dst.val B g.dst.val 0 Tb2 lo hib v true (by omega) (by dsimp only [H] at hHB hhibH;omega) hib2 with ⟨Td,hid,hwD,hidI,hhid⟩
    have hhidH:hid<=H:=by dsimp only [H] at *;omega
    clear hhid
    rw [← hd3] at hidI
    have hvO:bOf (some vO)=g.value v:=by
      have hba:bOf Ta.head.wire=v g.a:=by rw [← cS Ta _];exact hiaI.wire g.a
      have hbb:bOf Tb.head.wire=v g.b:=by rw [← cS Tb _];exact hibI.wire g.b
      dsimp only [vO,vA,vB];rw [bOf_nand,hba,hbb];rfl
    have hwD':TM0.step (eM Mg) ⟨.w7 (.wD vO),Td⟩ = some ⟨.r0 .nG,Td.write { Td.head with wire:=some vO }⟩ := by simp [TM0.step,eM]
    have hid1:EI C (pref ++ (g :: gs).flatMap Nand.code) p (Td.write { Td.head with wire:=some vO }) (g.dst.val:ℤ) lo hid (g.dst.val:ℤ) _ (g.write v) true :=
      eInv_wr { Td.head with wire:=some vO } hidI ⟨rfl,rfl,rfl,rfl⟩
        (fun i=>by by_cases e:i=g.dst;{ subst e;simp [Nand.write,hvO] };{ rw [if_neg (fun h=>e (Fin.ext (by omega)))];simp [Nand.write,e,hidI.wire i] })
        (fun z=>by by_cases e:z=(g.dst.val:ℤ);{ subst z;simpa [cS] using hidI.oM (g.dst.val:ℤ) };{ rw [if_neg e];exact hidI.oM z })
    rcases resetW Mg .nG g.dst.val hid1 with ⟨Td2,hreD,hid2⟩
    let p4:=p3 ++ field g.dst.val;have hd4:pref ++ (g :: gs).flatMap Nand.code=p4 ++ gs.flatMap Nand.code:=hd3
    have hl4:p4.length=p3.length+g.dst.val+1:=by simp [p4,field];omega
    rw [← hl4,hd4] at hid2
    rcases runGates Mg C p B gs p4 Td2 lo hid (g.write v) (by rw [← hd4];dsimp only [H] at hHB hhidH;omega) hid2 with ⟨T',hi',hrec,hiF,hhi'⟩
    rw [← hd4] at hiF hhi'
    refine ⟨T',hi',(Ri.st hs1 <| Ri.st hs2 <| Ri.st hs3 <| hwA.t <| Ri.st hrA <| hreA.t <| hwB.t <| Ri.st hrB <| hreB.t <| hwD.t <| Ri.st hwD' <| hreD.t hrec).m ?_,hiF,by dsimp only [H] at hhidH;omega⟩
    have hm1:=Nat.mul_le_mul_right (2*B+8) (by omega:g.a.val+1<=n+C.ancillas)
    have hm2:=Nat.mul_le_mul_right (2*B+8) (by omega:g.b.val+1<=n+C.ancillas)
    have hm3:=Nat.mul_le_mul_right (2*B+8) (by omega:g.dst.val+1<=n+C.ancillas)
    have h3m:3*(n+C.ancillas)*(2*B+8)=3*((n+C.ancillas)*(2*B+8)):=by ring
    have hiaB:(hia - lo).toNat<=B:=by omega
    have hibB:(hib - lo).toNat<=B:=by omega
    have hidB:(hid - lo).toNat<=B:=by omega
    simp only [length_cons];rw [Nat.add_mul gs.length 1,Nat.one_mul];omega
lemma fOut_l {sg:ℕ} (Mg:Machine sg) (oIdx:ℕ) :
    ∀ (r k:ℕ) (T:Tape ES),k+r=oIdx->(∀ z:ℤ,(cA T (k:ℤ) z).oM=decide (z=(oIdx:ℤ))) ->
      ∃ T',Ri (eM Mg) ⟨.f1,T⟩ ⟨.f2 (blOf (cA T (k:ℤ) (oIdx:ℤ)).wire),T'⟩ (r+1)/\(∀ z:ℤ,cA T' (oIdx:ℤ) z=cA T (k:ℤ) z)
  | 0,k,T,hkr,hom=>by
    obtain rfl:k=oIdx:=by omega
    exact ⟨T,Ri.s (by simp [TM0.step,eM,show T.head.oM=true by rw [← cS T _,hom];simp,cS]),fun _=>rfl⟩
  | r+1,k,T,hkr,hom=>by
    have hh:T.head.oM=false:=by rw [← cS T _,hom];simp [show (k:ℤ)≠(oIdx:ℤ) by omega]
    have h1:TM0.step (eM Mg) ⟨.f1,T⟩ = some ⟨.f1,T.move .right⟩ := by simp [TM0.step,eM,hh]
    have hc1:∀ z,cA (T.move .right) ((k+1:ℕ):ℤ) z=cA T (k:ℤ) z:=by intro z;rw [show ((k+1:ℕ):ℤ)=(k:ℤ)+1 by omega,cR]
    rcases fOut_l Mg oIdx r (k+1) (T.move .right) (by omega) (fun z=>by rw [hc1 z];exact hom z) with ⟨T',hr,hc'⟩
    rw [hc1 oIdx] at hr
    exact ⟨T',(Ri.st h1 hr).m (by omega),fun z=>by rw [hc' z,hc1 z]⟩
lemma fEnd_l {sg:ℕ} (Mg:Machine sg) (ans:Bool) (lo hi:ℤ) :
    ∀ (r:ℕ) (k:ℤ) (T:Tape ES),lo<=k->k<=hi+1->(hi+1 - k).toNat=r ->
      (∀ z,lo<=z/\z<=hi->(cA T k z).oT=pc z 0)->(∀ z,z<lo\/hi<z->cA T k z=default) ->
      ∃ T',Ri (eM Mg) ⟨.f2 ans,T⟩ ⟨.halt,T'⟩ (r+1)/\T'.right₀ = ListBlank.mk [eS.embed ans]
  | 0,k,T,_,_,hr,_,hout=>by
    obtain rfl:k=hi+1:=by omega
    have hd:T.head=default:=by rw [← cS T _];exact hout _ (Or.inr (by omega))
    let T1:=T.write (eS.embed ans)
    refine ⟨T1,Ri.s (by simp [TM0.step,eM,hd,T1]),?_⟩
    apply ListBlank.ext;intro j;rw [Tape.right₀_nth,nth_mk];dsimp only [T1]
    cases j with
    | zero=>simp [Tape.write]
    | succ j =>
      rw [Tape.write_nth,if_neg (by omega)]
      have :=hout ((hi+1)+((j+1:ℕ):ℤ)) (Or.inr (by omega));simp only [cA,add_sub_cancel_left] at this;rw [this,List.getI_eq_default _ (by simp)]
  | r+1,k,T,hlo,hhi,hr,ho,hout=>by
    have hv:T.head.oT≠.unv:=by rw [← cS T k,ho k ⟨hlo,by omega⟩];exact pc_ne _ _
    have h1:TM0.step (eM Mg) ⟨.f2 ans,T⟩ = some ⟨.f2 ans,T.move .right⟩ := by cases ht:T.head.oT <;> simp [TM0.step,eM,ht] at hv ⊢
    rcases fEnd_l Mg ans lo hi r (k+1) (T.move .right) (by omega) (by omega) (by omega)
        (fun z hz=>by rw [cR];exact ho z hz) (fun z hz=>by rw [cR];exact hout z hz) with ⟨T',hr',ho'⟩
    exact ⟨T',(Ri.st h1 hr').m (by omega),ho'⟩
theorem mainThm (F:∀ n,Program Nand n) (hUnif:Uniform F (fun {w} => Nand.code (w:=w))) (hSize:PolySize F) :
    PolyTransduces (fun x:Word=>x) (fun x:Word=>[decide (answer F x=1)]):=by
  rcases hUnif with ⟨sg,Mg,cg,kg,hrg⟩;rcases hSize with ⟨cs,ks,hsz⟩
  let M:=3*cg+cs+4;let K:=3*(kg+ks+1);let Ctot:=120*M ^ 3
  apply compBit eS (eM Mg) Ctot K;intro x
  let n:=x.length;let C:=F n;let w:=n+C.ancillas;let G:=C.gates.length;let desc:=C.code Nand.code
  rcases hrg n with ⟨zg,⟨⟨⟨stg,hevg⟩,hleg⟩⟩,hhg,hog⟩;dsimp only at hleg
  have hrp:(List.replicate n true).length=n:=length_replicate;rw [hrp] at hleg
  have hdl:desc.length<=n+stg:=by simpa [desc,hrp] using out_len_le ⟨zg,⟨⟨⟨stg,hevg⟩,le_rfl⟩⟩,hhg,hog⟩
  have hszn:w+G<=cs*(n+1) ^ ks:=hsz n
  rcases p1_r Mg x with ⟨T1,hr1,hg1⟩
  rcases p2_sim Mg x stg (TM0.init ((List.replicate n true).map some)) zg T1 0 0 (n:ℤ) hevg hg1 with ⟨T2,p,lo2,hi2,hr2,hg2,hlo2,hhi2⟩
  have hMgn:Mg zg.q T2.head.desc=none:=by
    have hh:T2.head.desc=zg.Tape.head:=by have :=congrArg Tape.head hg2.desc;simpa [dM] using this
    simp only [TM0.step,Option.map_eq_none_iff] at hhg;rwa [hh]
  have h2to25:TM0.step (eM Mg) ⟨.p2S zg.q,T2⟩ = some ⟨.q0,T2⟩ := by simp [TM0.step,eM,hMgn]
  rcases p25_r Mg x C desc T2 p lo2 hi2 zg.Tape hg2 hog with ⟨T3,hr25,hi3⟩
  let B:=2*n+3*stg+w + 2
  have hmaxB:max hi2 (max (w:ℤ) (p+(desc.length:ℤ))) - lo2<=(B:ℤ):=by have :=hg2.ph;dsimp only [B];omega
  let s0:=field C.output.val ++ field G ++ C.gates.flatMap Nand.code
  have hds0:desc=[] ++ field C.ancillas ++ s0:=by simp [desc,s0,Program.code,G,laA]
  rw [hds0] at hi3
  rcases skipF Mg .wO [] s0 C.ancillas C.ancillas 0 T3 lo2 hi2 0 (initial x C.ancillas) false (by omega) (by simpa using hi3) with ⟨T4,hi4,hsk0,hi4I,hhi4⟩
  let p1:=field C.ancillas;let s1:=field G ++ C.gates.flatMap Nand.code
  have hds1:desc=p1 ++ field C.output.val ++ s1:=by simp [desc,p1,s1,Program.code,G,laA]
  have hlp1:p1.length=C.ancillas+1:=by simp [p1,field]
  rw [← hds0,hds1] at hi4I
  have hlo_out:p1.length+C.output.val+1<=desc.length:=by rw [hds1];simp only [length_append,fldL];omega
  have hout_lt:=C.output.isLt
  have hhi4l:hi4<=max hi2 (p+(desc.length:ℤ)):=by simp only [List.length_nil,Nat.zero_add] at hhi4;have :C.ancillas+1<=desc.length:=(by rw [hds0];simp only [length_append,fldL];omega);omega
  rcases walkF Mg (p:=p) .mO p1 s1 C.output.val B C.output.val 0 T4 lo2 hi4 (initial x C.ancillas) false (by omega) (by omega) (by simpa [hlp1] using hi4I) with ⟨T5,hi5,hwOut,hi5I,hhi5⟩
  rw [← hds1] at hi5I
  have hmk:TM0.step (eM Mg) ⟨.w7 .mO,T5⟩ = some ⟨.r0 .sG,T5.write { T5.head with oM:=true }⟩ := by simp [TM0.step,eM]
  have hi5':EI C desc p (T5.write { T5.head with oM:=true }) (C.output.val:ℤ) lo2 hi5 (C.output.val:ℤ) _ (initial x C.ancillas) true :=
    eInv_wr { T5.head with oM:=true } hi5I ⟨rfl,rfl,rfl,rfl⟩
      (fun i=>by by_cases e:(i.val:ℤ)=(C.output.val:ℤ);{ have hw:=hi5I.wire i;rw [e,cS] at hw;rw [if_pos e];exact hw };{ rw [if_neg e];exact hi5I.wire i })
      (fun z=>by by_cases e:z=(C.output.val:ℤ);{ subst z;simp };{ rw [if_neg e,hi5I.oM z];simp [e] })
  rcases resetW Mg .sG C.output.val hi5' with ⟨T6,hreOut,hi6I⟩
  let p2:=p1 ++ field C.output.val;let s2:=C.gates.flatMap Nand.code
  have hds2:desc=p2 ++ field G ++ s2:=by simp [desc,p2,s2,p1,Program.code,G]
  have hlp2:p2.length=p1.length+C.output.val+1:=by simp [p2,field];omega
  rw [hds2] at hi6I
  rcases skipF Mg .gP p2 s2 G G 0 T6 lo2 hi5 0 (initial x C.ancillas) true (by omega) (by simpa [hlp2] using hi6I) with ⟨T7,hi7,hskG,hi7I,hhi7⟩
  let p3:=p2 ++ field G;have hds3:desc=p3 ++ C.gates.flatMap Nand.code:=by simp [desc,p3,p2,p1,Program.code,G]
  have hlp3:p3.length=p2.length+G + 1:=by simp [p3,field];omega
  rw [← hds2,hds3,← hlp3] at hi7I
  have hhi7l:hi7<=max hi2 (max (w:ℤ) (p+(desc.length:ℤ))):=by have :p2.length+G + 1<=desc.length:=(by rw [hds2];simp only [length_append,fldL];omega);omega
  rcases runGates Mg C p B C.gates p3 T7 lo2 hi7 (initial x C.ancillas) (by rw [← hds3];omega) hi7I with ⟨T8,hi8,hrG,hi8I,hhi8⟩
  rw [← hds3] at hi8I hhi8
  rcases seekE (Mg:=Mg) .f0 ES.oT (fun s h=>by simp [eM,h]) (fun s h=>by simp [eM,h]) hi8I hi8I.l0 hi8I.h0 (fun z hz=>(hi8I.tags z hz).1) with ⟨T9,hgO,hi9,hh9⟩
  have h9s:TM0.step (eM Mg) ⟨.f0,T9⟩ = some ⟨.f1,T9⟩ := by simp [TM0.step,eM,hh9]
  rcases fOut_l Mg C.output.val C.output.val 0 T9 (by omega) (fun z=>by simpa using hi9.oM z) with ⟨T10,hscO,hc10⟩
  simp only [Nat.cast_zero] at hscO hc10
  have hans:blOf (cA T9 0 (C.output.val:ℤ)).wire=decide (answer F x=1):=by rw [blOf_dec,hi9.wire C.output];rfl
  rw [hans] at hscO
  have hout_hi8:(C.output.val:ℤ)<=hi8:=by by_contra hgt;have hd:=hi9.outB (C.output.val:ℤ) (Or.inr (by omega));have hm:=hi9.oM (C.output.val:ℤ);rw [hd] at hm;simp at hm
  rcases fEnd_l Mg (decide (answer F x=1)) lo2 hi8 (hi8+1 - (C.output.val:ℤ)).toNat (C.output.val:ℤ) T10 (by have :=hi9.l0;omega) (by omega) rfl
      (fun z hz=>by rw [hc10 z];exact (hi9.tags z hz).1) (fun z hz=>by rw [hc10 z];exact hi9.outB z hz) with ⟨Tfin,hscE,hfin⟩
  refine ⟨⟨.halt,Tfin⟩,?_,rfl,hfin⟩
  have htot:=hr1.t hr2 |>.t (Ri.st h2to25 <| hr25.t hsk0 |>.t hwOut |>.t (Ri.st hmk <| hreOut.t hskG |>.t hrG |>.t hgO |>.t (Ri.st h9s <| hscO.t hscE)))
  refine htot.m ?_
  let P:=(n+1) ^ (kg+ks+1);let Q:=M*P
  have hP1:1<=P:=Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hQ1:1<=Q:=Nat.mul_pos (by dsimp only [M];omega) hP1
  have hQ12:Q<=Q*Q:=Nat.le_mul_of_pos_right Q hQ1
  have hQ23:Q*Q<=Q*Q * Q:=Nat.le_mul_of_pos_right _ hQ1
  have hQ13:Q<=Q*Q * Q:=le_trans hQ12 hQ23
  have hQ3:Q*Q * Q=M ^ 3*(n+1) ^ K:=by
    dsimp only [Q,P,K]
    rw [show M*(n+1) ^ (kg+ks+1)*(M*(n+1) ^ (kg+ks+1))*(M*(n+1) ^ (kg+ks+1)) =
      M ^ 3*((n+1) ^ (kg+ks+1)*(n+1) ^ (kg+ks+1)*(n+1) ^ (kg+ks+1)) by ring,← Nat.pow_add,← Nat.pow_add]
    congr 2;omega
  have hnP:n+1<=P:=by simpa [P] using Nat.le_self_pow (by omega:kg+ks+1≠0) (n+1)
  have hstP:stg<=cg*P:=le_trans hleg (Nat.mul_le_mul_left cg (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
  have hwgP:w+G<=cs*P:=le_trans hszn (Nat.mul_le_mul_left cs (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
  have hBQ:B<=Q:=by
    dsimp only [B,Q,M];have :3*stg<=3*cg*P:=by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 3 hstP
    calc 2*n+3*stg+w + 2<=2*P+3*cg*P+cs*P+2*P:=by omega
      _=(3*cg+cs+4)*P:=by ring
  have hGQ:G<=Q:=by dsimp only [Q,M];have :cs*P<=(3*cg+cs+4)*P:=Nat.mul_le_mul_right P (by omega);omega
  have hhi2B:(hi2 - lo2).toNat<=B:=by have :=hg2.ph;omega
  have hhi5B:(hi5 - lo2).toNat<=B:=by omega
  have hhi8B:(hi8 - lo2).toNat<=B:=by omega
  have hdO:(0 - (p+(desc.length:ℤ))).natAbs<=B:=by have :=hi8I.lp;have :=hi8I.ph;have :=hi8I.l0;have :=hi8I.h0;omega
  have hdE:(hi8+1 - (C.output.val:ℤ)).toNat<=B+1:=by have :=hi9.l0;omega
  have h1:(C.output.val+1)*(2*B+8)<=10*(Q*Q):=by
    calc (C.output.val+1)*(2*B+8)<=Q*(10*Q):=Nat.mul_le_mul (by omega) (by omega)
      _=10*(Q*Q):=by ring
  have h2:G*(3*w * (2*B+8)+6*w+3*B+12)<=51*(Q*Q * Q):=by
    have hin:3*w * (2*B+8)+6*w+3*B+12<=51*(Q*Q):=by
      have hwb:w*B<=Q*Q:=Nat.mul_le_mul (by omega) hBQ
      have :6*(w*B)<=6*(Q*Q):=Nat.mul_le_mul_left 6 hwb
      have :30*w<=30*(Q*Q):=Nat.mul_le_mul_left 30 (le_trans (by omega) hQ12)
      have :3*B<=3*(Q*Q):=Nat.mul_le_mul_left 3 (le_trans hBQ hQ12)
      have :12<=12*(Q*Q):=by omega
      linarith
    calc G*(3*w * (2*B+8)+6*w+3*B+12)<=Q*(51*(Q*Q)):=Nat.mul_le_mul hGQ hin
      _=51*(Q*Q * Q):=by ring
  have hCtot:Ctot*(n+1) ^ K=120*(Q*Q * Q):=by dsimp only [Ctot];rw [Nat.mul_assoc,← hQ3]
  have hxQ:x.length<=Q:=by dsimp only [B,n] at hBQ;omega
  have hsQ:stg<=Q:=by omega
  have hwQ:n+C.ancillas<=Q:=by dsimp only [B,w] at hBQ;omega
  rw [hCtot];dsimp only [G,w] at h2 hGQ;omega
end NandEvaluator
end PEqualBQP.Outside.L_child_ad877370a4bd4825df738ab81f154dcc84ece9426823c2daa8bbc5c3169f164e
theorem PEqualBQP.Outside.L_child_ad877370a4bd4825df738ab81f154dcc84ece9426823c2daa8bbc5c3169f164e :
    ∀ (x1 : (x1 : ℕ) → PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand x1),
      (PEqualBQP.UniformLanguages.Uniform x1 fun {x2 : ℕ} => PEqualBQP.UniformLanguages.Nand.code) →
      PEqualBQP.UniformLanguages.PolySize x1 →
      (∀ (x4 : ℕ), PEqualBQP.UniformLanguages.Fresh (x1 x4)) →
      PEqualBQP.UniformLanguages.PolyTransduces
        (fun (x5 : PEqualBQP.UniformLanguages.Word) => x5)
        fun (x5 : PEqualBQP.UniformLanguages.Word) =>
          [Decidable.decide (PEqualBQP.UniformLanguages.answer x1 x5 = (1 : Fin (2 : ℕ)))] :=
  fun F hUnif hSize _ =>
    PEqualBQP.Outside.L_child_ad877370a4bd4825df738ab81f154dcc84ece9426823c2daa8bbc5c3169f164e.mainThm
      F hUnif hSize
