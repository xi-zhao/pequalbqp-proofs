import PEqualBQP.Defs
namespace PEqualBQP.Outside.L_child_260952f5066e5e0f77952b727d5823315a92c7666570a854dc9e7e44ac83af58
open PEqualBQP.UniformLanguages
abbrev Y:=Bool.true
abbrev dO:=Bool.false
abbrev D:=@Option.some
abbrev N:=@Option.none
abbrev V:=@Function.update
abbrev Z:=@List.replicate
abbrev U:=@field
abbrev O:=@List.reverse
@[simp] lemma Vi{a b}[DecidableEq a](f:a->b)(x:a)(y z:b):V (V f x y) x z=V f x z:=Function.update_idem ..
@[simp] lemma Vs{a b}[DecidableEq a](f:a->b)(x:a)(y:b):V f x y x=y:=Function.update_self ..
lemma Vn{a b}[DecidableEq a]{x y:a}(h:y≠x)(f:a->b)(v:b):V f x v y=f y:=Function.update_of_ne h ..
lemma Ve{a b}[DecidableEq a](x:a)(f:a->b):V f x (f x)=f:=Function.update_eq_self ..
lemma Oa{a}(x y:List a):O (x++y)=O y++O x:=List.reverse_append
lemma Oc{a}(x:a)(y:List a):O (x::y)=O y++[x]:=List.reverse_cons
lemma Ov{a}(x:List a):O (O x)=x:=List.reverse_reverse x
@[simp] lemma Or{a}(n:ℕ)(x:a):O (Z n x)=Z n x:=List.reverse_replicate
lemma Ol{a}(x:List a):(O x).length=x.length:=List.length_reverse
@[simp] lemma Zs{a}(n:ℕ)(x:a):Z (n+1) x=x::Z n x:=List.replicate_succ
@[simp] lemma Zz{a}(x:a):Z 0 x=[]:=List.replicate_zero
@[simp] lemma Zm{a b}(f:a->b)(n:ℕ)(x:a):(Z n x).map f=Z n (f x):=List.map_replicate
@[simp] lemma Zca{a}(n:ℕ)(x:a)(l:List a):Z n x++x::l=x::(Z n x++l):=by rw[<- List.cons_append,<- List.replicate_succ,List.replicate_succ',List.append_assoc];rfl
lemma Za{a}(m n:ℕ)(x:a):Z (m+n) x=Z m x++Z n x:=List.replicate_add ..
abbrev dQ:=@QGate.code
abbrev dR:=@List.append_assoc
abbrev dS:=@List.flatMap_append
abbrev dT:=@List.flatMap_cons
abbrev dV:=@List.length_append
abbrev dW:=@List.length_replicate
abbrev dX:=@List.drop_eq_getElem_cons
abbrev dY:=@Function.iterate_succ_apply
abbrev dZ:=@Function.iterate_zero_apply
abbrev e4:=@List.finRange
abbrev e5:=@congrArg
abbrev e6:=QGate
abbrev e7:=Word
abbrev e8:=Bits
abbrev e9:=Program
abbrev ea:=Machine
abbrev eb:=Inhabited
abbrev ec:=DecidableEq
abbrev ed:=Option
abbrev ee:=Bool
abbrev J:=Fin
abbrev E:=List
abbrev ef:=@Turing.ListBlank.mk
abbrev eg:=@Nat.add_mul
abbrev eh:=@Nat.one_mul
abbrev ei:=@Nat.add_comm
abbrev ej:=@Nat.mul_le_mul_right
abbrev ek:=@Nat.mul_le_mul_left
abbrev el:=@Nat.succ_pos
abbrev em:=@Nat.pow_le_pow_right
abbrev en:=@Nat.mod_eq_of_lt
abbrev eo:=@Option.some.injEq
abbrev ep:=@Option.bind_some
abbrev er:=@Finset.mem_univ
abbrev es:=@Equiv.symm_apply_apply
abbrev et:=@Fin.ext
abbrev eu:=@Turing.TM1.Stmt
abbrev ev:=@Complex.normSq
abbrev ew:=@QGate.rnand
abbrev ex:=@Turing.ListBlank.head
abbrev ey:=@Matrix.of_apply
section BTM
open Turing Function List
section Core
abbrev A:=ed ee
lemma a0{α:Type*}(f:α->ed α):∀ j,(λ v:ed α=>v.bind f)^[j] N=N
 | 0=>rfl | j+1=>by rw[dY,Option.bind_none,a0]
abbrev a1{Γ Λ:Type*}[eb Γ][eb Λ](M:TM0.Machine Γ Λ)(v:ed (TM0.Cfg Γ Λ)):=v.bind (TM0.step M)
def a2{c d:Type*}[eb c][eb d](M:TM0.Machine c d)(c₁ c₂:TM0.Cfg c d)(t:ℕ):Prop:=∃ m ≤ t,(a1 M)^[m] (D c₁)=D c₂
lemma a2.refl{d e:Type*}[eb d][eb e](M:TM0.Machine d e)(c):a2 M c c 0:=⟨0,le_rfl,rfl⟩
lemma a2.t{k r:Type*}[eb k][eb r]{M:TM0.Machine k r}{c₁ c₂ c3 t₁ t2}(g:a2 M c₁ c₂ t₁)(h:a2 M c₂ c3 t2):a2 M c₁ c3 (t₁+t2):=by
 rcases g with ⟨c,j,d⟩;rcases h with ⟨w,x,e⟩;exact ⟨w+c,by omega,by rw[iterate_add_apply,d,e]⟩
lemma a2.m{d g:Type*}[eb d][eb g]{M:TM0.Machine d g}{c₁ c₂ t₁ t2}(h:a2 M c₁ c₂ t₁)(c:t₁<=t2:=by omega):a2 M c₁ c₂ t2:=by rcases h with ⟨m,j,e⟩;exact ⟨m,le_trans j c,e⟩
def X{c d e:Type*}[eb c](M:d->eu c d e)(c₁ c₂:TM1.Cfg c d e)(t:ℕ):Prop:=∃ m ≤ t,(λ v=>v.bind (TM1.step M))^[m] (D c₁)=D c₂
lemma X.refl{d e g:Type*}[eb d](M:e->eu d e g)(c):X M c c 0:=⟨0,le_rfl,rfl⟩
lemma X.s{c d e:Type*}[eb c]{M:d->eu c d e}{c₁ c₂}(h:TM1.step M c₁=D c₂):X M c₁ c₂ 1:=⟨1,le_rfl,by simpa using h⟩
lemma X.t{k r y:Type*}[eb k]{M:r->eu k r y}{c₁ c₂ c3 t₁ t2}(g:X M c₁ c₂ t₁)(h:X M c₂ c3 t2):X M c₁ c3 (t₁+t2):=by
 rcases g with ⟨c,j,d⟩;rcases h with ⟨w,x,e⟩;exact ⟨w+c,by omega,by rw[iterate_add_apply,d,e]⟩
lemma X.m{d g k:Type*}[eb d]{M:g->eu d g k}{c₁ c₂ t₁ t2}(h:X M c₁ c₂ t₁)(c:t₁<=t2:=by omega):X M c₁ c₂ t2:=by rcases h with ⟨m,j,e⟩;exact ⟨m,le_trans j c,e⟩
def a3{Γ Λ σ:Type*}:eu Γ Λ σ->ℕ
 | .move _ q | .write _ q=>a3 q+1
 | .load _ q=>a3 q
 | .branch _ q1 q2=>max (a3 q1) (a3 q2)
 | .goto _ | .halt=>1
lemma a4{j k r:Type*}[eb j][eb k][eb r](M:k->eu j k r)(q:eu j k r)(v:r)(T:Tape j):∃ m,1<=m/\m<=a3 q/\ (a1 (TM1to0.tr M))^[m] (D ⟨(D q,v),T⟩)=D (TM1to0.trCfg M (TM1.stepAux q v T)):=by
 induction q generalizing v T with
 | move d q ih=>obtain ⟨m,_,c,e⟩:=ih v (T.move d);exact ⟨m+1,by omega,by simp[a3];omega,by rw[dY];exact e⟩
 | write f q ih=>obtain ⟨m,_,c,e⟩:=ih v (T.write (f T.head v));exact ⟨m+1,by omega,by simp[a3];omega,by rw[dY];exact e⟩
 | load f q ih=>
  obtain ⟨m,g,c,e⟩:=ih (f T.head v) T;cases m with | zero=>omega | succ m=>exact ⟨m+1,by omega,c,by rw[dY] at e ⊢;exact e⟩
 | branch p q1 q2 ih₁ ih₂=>
  cases h : p T.head v
  . obtain ⟨m,g,c,e⟩:=ih₂ v T;cases m with | zero=>omega | succ m=>
     refine ⟨m+1,by omega,le_trans c (le_max_right _ _),?_⟩
     rw[dY] at e ⊢;have w:TM0.step (TM1to0.tr M) ⟨(D (.branch p q1 q2),v),T⟩=TM0.step (TM1to0.tr M) ⟨(D q2,v),T⟩:=(by simp[TM0.step,TM1to0.tr,TM1to0.trAux,h]);simpa[a1,w,TM1.stepAux,h] using e
  . obtain ⟨m,g,c,e⟩:=ih₁ v T;cases m with | zero=>omega | succ m=>
     refine ⟨m+1,by omega,le_trans c (le_max_left _ _),?_⟩
     rw[dY] at e ⊢;have w:TM0.step (TM1to0.tr M) ⟨(D (.branch p q1 q2),v),T⟩=TM0.step (TM1to0.tr M) ⟨(D q1,v),T⟩:=(by simp[TM0.step,TM1to0.tr,TM1to0.trAux,h]);simpa[a1,w,TM1.stepAux,h] using e
 | goto _=>exact ⟨1,le_rfl,le_rfl,by simp[a1,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]⟩
 | halt=>exact ⟨1,le_rfl,le_rfl,by simp[a1,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]⟩
lemma a5{d c e:Type*}[Fintype c][eb c](M:c->eu d c e):TM1.Supports M Finset.univ:=by
 refine ⟨er _,λ q _=>?_⟩;generalize M q=s
 induction s with | move _ _ ih | write _ _ ih | load _ _ ih=>exact ih | branch _ _ _ ih1 ih2=>exact ⟨ih1,ih2⟩ | goto _=>intro _ _;exact er _ | halt=>trivial
lemma a6{Λ σ:Type*}[Fintype Λ][ec Λ][eb Λ][Fintype σ][ec σ][eb σ](M:Λ->eu A Λ σ):∃ (s C:ℕ) (W:ea s),∀(x y:e7) (t:ℕ),(∃ (v:σ) (T:Tape A),X M (TM1.init (x.map D)) ⟨N,v,T⟩ t/\T.right₀=ef (y.map D))->OutputsWithin W x y (C*t):=by
 classical
 let S:=TM1to0.trStmts M Finset.univ;have r:TM0.Supports (TM1to0.tr M) ↑S:=TM1to0.tr_supports M (a5 M);have g:(default:TM1to0.Λ' M) ∈ S:=r.1;have hpos:0< Fintype.card {q // q ∈ S}:=Fintype.card_pos_iff.mpr ⟨⟨default,g⟩⟩;let s:=Fintype.card {q // q ∈ S} - 1;let e0:{q // q ∈ S} ≃ J (s+1):=(Fintype.equivFin _).trans (finCongr (by omega));let e:{q // q ∈ S} ≃ J (s+1):=e0.trans (Equiv.swap (e0 ⟨default,g⟩) 0);have he0:e ⟨default,g⟩=0:=(by simp[e]);let W:ea s:=λ q a=>match h:TM1to0.tr M (e.symm q).1 a with
  | none=>N | some (q',j)=>D (e ⟨q',r.2 h (e.symm q).2⟩,j)
 let C:=Finset.univ.sup (λ l:Λ=>a3 (M l))+1;refine ⟨s,C,W,λ x y t ⟨v,T,hrun1,hright⟩=>?_⟩
 have h0:a2 (TM1to0.tr M) (TM0.init (x.map D)) ⟨(N,v),T⟩ (C*t):=by
  rcases hrun1 with ⟨m,hm,he⟩
  have haux:∀ k c₁ c₂,(λ u=>u.bind (TM1.step M))^[k] (D c₁)=D c₂->a2 (TM1to0.tr M) (TM1to0.trCfg M c₁) (TM1to0.trCfg M c₂) (C*k):=by
   intro k;induction k with
   | zero=>intro c₁ c₂ h;simp only[dZ,eo] at h;subst h;exact a2.refl _ _
   | succ k ih=>
    intro c₁ c₂ h;rw[dY] at h;cases L : TM1.step M c₁ with
    | none=>
     simp only[ep,L] at h;rw[a0] at h;cases h
    | some mid=>
     simp only[ep,L] at h;rcases c₁ with ⟨c,F,T1⟩
     cases c with
     | none=>simp[TM1.step] at L
     | some c=>simp only[TM1.step,eo] at L;subst L;obtain ⟨m1,_,hmb,he1⟩:=a4 M (M c) F T1;have hle:a3 (M c)<=C:=le_trans (Finset.le_sup (f:=λ l:Λ=>a3 (M l)) (er c)) (Nat.le_succ _);have r1:a2 (TM1to0.tr M) (TM1to0.trCfg M ⟨D c,F,T1⟩) (TM1to0.trCfg M (TM1.stepAux (M c) F T1)) C:=⟨m1,le_trans hmb hle,he1⟩;exact (r1.t (ih _ c₂ h)).m (by rw[Nat.mul_succ];omega)
  exact (haux m _ _ he).m (ek C hm)
 rcases h0 with ⟨m0,hm0,he0'⟩
 have h3:∀ k (c₁ c₂:TM0.Cfg A (TM1to0.Λ' M)) (h1:c₁.q ∈ S),(a1 (TM1to0.tr M))^[k] (D c₁)=D c₂->∃ h2:c₂.q ∈ S,(a1 W)^[k] (D ⟨e ⟨c₁.q,h1⟩,c₁.Tape⟩)=D ⟨e ⟨c₂.q,h2⟩,c₂.Tape⟩:=by
  intro k;induction k with
  | zero=>intro c₁ c₂ h1 h;simp only[dZ,eo] at h;subst h;exact ⟨h1,rfl⟩
  | succ k ih=>
   intro c₁ c₂ h1 h;rw[dY] at h;cases L : TM0.step (TM1to0.tr M) c₁ with
   | none=>
    simp only[a1,ep,L] at h;rw[a0] at h;cases h
   | some mid=>
    simp only[a1,ep,L] at h;simp only[TM0.step,Option.map_eq_some_iff] at L;rcases L with ⟨⟨q',j⟩,htr,rfl⟩;have w:q' ∈ S:=r.2 htr h1
    have h4:W (e ⟨c₁.q,h1⟩) c₁.Tape.head=D (e ⟨q',w⟩,j):=by
     simp only[W,es];split
     . rename_i hnone';simp only[es] at hnone';rw[htr] at hnone';cases hnone'
     . rename_i q'' act' hsome;simp only[es] at hsome;rw[htr] at hsome;cases hsome;rfl
    have R:TM0.step W ⟨e ⟨c₁.q,h1⟩,c₁.Tape⟩=D ⟨e ⟨q',w⟩,match j with | .move d=>c₁.Tape.move d | .write a=>c₁.Tape.write a⟩:=by
     cases j<;>simp[TM0.step,h4]
    obtain ⟨h2,h5⟩:=ih _ c₂ w h;refine ⟨h2,?_⟩
    rw[dY,a1,ep,R];cases j<;>exact h5
 obtain ⟨hend,z⟩:=h3 m0 (TM0.init (x.map D)) ⟨(N,v),T⟩ g he0';refine ⟨⟨e ⟨(N,v),hend⟩,T⟩,⟨⟨⟨m0,?_⟩,hm0⟩⟩,?_,hright⟩
 . have hi:(⟨e ⟨(TM0.init (x.map D):TM0.Cfg A (TM1to0.Λ' M)).q,g⟩,(TM0.init (x.map D):TM0.Cfg A (TM1to0.Λ' M)).Tape⟩:TM0.Cfg A (J (s+1)))=TM0.init (x.map D):=by simp[TM0.init,he0]
   rw[hi] at z;exact z
 . simp only[TM0.step,W];split;· rfl
   . rename_i hsome;simp[TM1to0.tr] at hsome
def a7(L R:E A):Tape A:=Tape.mk' (ef L) (ef R)
def G{c:Type*}(q:c)(L R:E A):TM1.Cfg A c Unit:=⟨D q,(),a7 L R⟩
lemma a8:(ef [N]:ListBlank A)=ef []:=Quotient.sound' (Or.inr ⟨1,rfl⟩)
lemma a9:(ef []:ListBlank A)=ListBlank.cons N (ef []):=a8.symm
lemma aa(l:E A):ef (l++[N])=ef l:=by
 induction l with | nil=>exact a8 | cons a l ih=>simp[<- ListBlank.cons_mk,ih]
def ab{c:Type*}(d e g:eu A c Unit):eu A c Unit:=.branch (λ a _=>a.isSome) (.branch (λ a _=>a == D Y) g e) d
@[simp] lemma ac(L:E A)(a:A)(R:E A):(a7 L (a::R)).head=a:=by simp[a7,<- ListBlank.cons_mk]
@[simp] lemma ad(L:E A):(a7 L []).head=N:=rfl
@[simp] lemma ae(L:E A)(a:A)(R:E A):(a7 L (a::R)).move .right=a7 (a::L) R:=by simp[a7,Tape.move,Tape.mk',<- ListBlank.cons_mk]
@[simp] lemma af(L:E A):(a7 L []).move .right=a7 (N::L) []:=by
 unfold a7;conv_lhs=>rw[a9]
 simp[Tape.move,Tape.mk',ListBlank.cons_mk]
@[simp] lemma ag(a:A)(L R:E A):(a7 (a::L) R).move .left=a7 L (a::R):=by
 simp only[a7,Tape.move,Tape.mk',<- ListBlank.cons_mk,ListBlank.head_cons,ListBlank.tail_cons];cases R with
 | nil=>simp[ListBlank.cons_mk];exact a8
 | cons _ _=>rfl
@[simp] lemma ah(R:E A):(a7 [] R).move .left=a7 [] (N::R):=by
 unfold a7;conv_lhs=>rw[a9]
 simp only[Tape.move,Tape.mk',ListBlank.head_cons,ListBlank.tail_cons];cases R with
 | nil=>simp[ListBlank.cons_mk];exact a8
 | cons _ _=>rfl
@[simp] lemma ai(L:E A)(a b:A)(R:E A):(a7 L (a::R)).write b=a7 L (b::R):=by simp[a7,Tape.write,Tape.mk',<- ListBlank.cons_mk]
@[simp] lemma aj(L:E A)(b:A):(a7 L []).write b=a7 L [b]:=by
 unfold a7;conv_lhs=>rw[a9]
 simp[Tape.write,Tape.mk',<- ListBlank.cons_mk]
@[simp] lemma ak{g:Type*}(c d e:eu A g Unit)(T:Tape A):TM1.stepAux (ab c d e) () T=match T.head with | none=>TM1.stepAux c () T | some false=>TM1.stepAux d () T | some true=>TM1.stepAux e () T:=by
 cases h : T.head with | none=>simp[ab,TM1.stepAux,h] | some b=>cases b<;>simp[ab,TM1.stepAux,h]
@[simp] lemma al{c d e:Type*}[eb c](M:d->eu c d e)(q:d)(v:e)(T:Tape c):TM1.step M ⟨D q,v,T⟩=D (TM1.stepAux (M q) v T):=rfl
lemma am{e:Type*}(M:e->eu A e Unit)(q:e)(c:∀(b:ee) L R,TM1.step M (G q L (D b::R))=D (G q (D b::L) R))(d:e7)(L R:E A):X M (G q L (d.map D++R)) (G q (O (d.map D)++L) R) d.length:=by
 induction d generalizing L with
 | nil=>exact X.refl _ _
 | cons b d ih=>simp only[map_cons,cons_append,Oc,dR];exact ((X.s (c b L (d.map D++R))).t (ih (D b::L))).m (by simp;omega)
inductive an (k:ℕ) (Q:Type) where
 | goto (next:Q)
 | push (i:J (k+1)) (b:ee) (next:Q)
 | pop (i:J (k+1)) (onEmpty:Q) (onFalse:Q) (onTrue:Q)
 | halt
abbrev ao(k:ℕ):=J (k+1)->E ee
abbrev ap(k:ℕ)(Q:Type):=Q × ao k
@[simp] def aq{k:ℕ}{Q:Type}(P:Q->an k Q):ap k Q->ed (ap k Q)
 | (q,S)=>match P q with
  | .goto next=>D (next,S)
  | .push i b next=>D (next,V S i (b::S i))
  | .pop i onE onF onT=>match S i with
   | []=>D (onE,S)
   | false::r=>D (onF,V S i r)
   | true::r=>D (onT,V S i r)
  | .halt=>N
def ar{k:ℕ}{Q:Type}(P:Q->an k Q)(c₁ c₂:ap k Q)(t:ℕ):Prop:=∃ m ≤ t,(λ v=>v.bind (aq P))^[m] (D c₁)=D c₂
lemma ar.refl{k:ℕ}{Q:Type}(P:Q->an k Q)(c):ar P c c 0:=⟨0,le_rfl,rfl⟩
lemma ar.s{k:ℕ}{Q:Type}{P:Q->an k Q}{c₁ c₂}(h:aq P c₁=D c₂):ar P c₁ c₂ 1:=⟨1,le_rfl,by simpa using h⟩
lemma ar.t{k:ℕ}{Q:Type}{P:Q->an k Q}{c₁ c₂ c3 t₁ t2}(g:ar P c₁ c₂ t₁)(h:ar P c₂ c3 t2):ar P c₁ c3 (t₁+t2):=by
 rcases g with ⟨c,j,d⟩;rcases h with ⟨r,w,e⟩;exact ⟨r+c,by omega,by rw[iterate_add_apply,d,e]⟩
lemma ar.m{k:ℕ}{Q:Type}{P:Q->an k Q}{c₁ c₂ t₁ t2}(h:ar P c₁ c₂ t₁)(c:t₁<=t2:=by omega):ar P c₁ c₂ t2:=by rcases h with ⟨m,d,e⟩;exact ⟨m,le_trans d c,e⟩
def au(k n:ℕ):ao k:=λ i=>if i=0 then Z n Y else []
def av(l:E ee):E A:=D Y::(O l).map D
def aw{k:ℕ}(S:ao k):E A:=(e4 (k+1)).flatMap (λ i=>av (S i)++[N])
def ax{k:ℕ}(S:ao k):ℕ:=∑ i:J (k+1),(S i).length
def ay{k:ℕ}(S:ao k)(m:ℕ):E A:=((e4 (k+1)).take m).flatMap (λ i=>av (S i)++[N])
def az{k:ℕ}(S:ao k)(m:ℕ):E A:=((e4 (k+1)).drop m).flatMap (λ i=>av (S i)++[N])
def aA:E A->Prop
 | [] | [_]=>True
 | none::none::_=>False
 | _::y::xs=>aA (y::xs)
lemma aB{e g:E A}(h:aA e)(j:aA g)(d:∀ l,e=l++[N]->∀ r,g=N::r->False):aA (e++g):=by
 induction e with
 | nil=>exact j
 | cons a e ih=>
  cases e with
  | nil=>
   cases g with
   | nil=>trivial
   | cons b g=>
    cases a with
    | some _=>simpa[aA] using j
    | none=>cases b with | none=>exact d [] rfl g rfl | some _=>simpa[aA] using j
  | cons b e=>
   cases a with
   | some c=>simp only[aA] at h;simpa[aA] using ih h (λ l hl r hr=>d (D c::l) (by simp[hl]) r hr)
   | none=>cases b with
    | none=>cases h
    | some c=>simp only[aA] at h;simpa[aA] using ih h (λ l hl r hr=>d (N::l) (by simp[hl]) r hr)
lemma aC{d:E A}(h:aA d):aA (O d):=by
 induction d with
 | nil=>trivial
 | cons a d ih=>
  cases d with
  | nil=>trivial
  | cons b d=>
   rw[Oc];apply aB
   . cases a with
     | some _=>exact ih (by simpa[aA] using h)
     | none=>cases b with | none=>cases h | some _=>exact ih (by simpa[aA] using h)
   . trivial
   . intro l e r g;cases g;rw[Oc] at e
     have c:=e5 (λ u=>u.getLast?) e;simp at c;subst c;exact h
lemma aD(b:ee)(c:E A)(h:aA c):aA (D b::c):=by
 cases c with | nil=>trivial | cons _ _=>simpa[aA] using h
lemma aE(l:E ee):aA (av l++[N]):=by
 have h:∀(w:e7),aA (w.map D++[N]):=λ w=>by
  induction w with | nil=>trivial | cons b w ih=>exact aD b _ ih
 exact aD Y _ (h (O l))
lemma aF{k:ℕ}(S:ao k)(l:E (J (k+1))):aA (l.flatMap (λ i=>av (S i)++[N])):=by
 induction l with
 | nil=>trivial
 | cons i l ih=>
  rw[dT];apply aB (aE (S i)) ih;intro _ _ r c;cases l with
  | nil=>cases c
  | cons j l'=>simp[av] at c
lemma aG{k:ℕ}(S:ao k):aA (aw S):=aF S _
lemma aH{a:A}{c:E A}(h:aA (a::c)):aA c:=by
 cases c with
 | nil=>trivial
 | cons b c=>cases a with
  | some _=>simpa[aA] using h
  | none=>cases b with | none=>cases h | some _=>simpa[aA] using h
lemma aI{k:ℕ}(S:ao k):aA (O (aw S)++[N]):=by
 apply aB (aC (aG S)) (show aA [N] from trivial);intro l g r d;cases d
 have e:e4 (k+1)=0::(e4 (k+1)).drop 1:=by have d:=dX (l:=e4 (k+1)) (i:=0) (by simp);simp only[drop_zero] at d;simpa using d
 have h:aw S=D Y::((O (S 0)).map D++[N]++((e4 (k+1)).drop 1).flatMap (λ i=>av (S i)++[N])):=(by unfold aw;rw[e,dT];simp[av]);rw[h] at g;have c:=e5 List.reverse g;simp at c
lemma aJ{u v:E A}(h:aA (u++v)):aA v:=by
 induction u with | nil=>exact h | cons a u ih=>exact ih (aH h)
lemma aK{k:ℕ}(S:ao k):(aw S).length=ax S+2*(k+1):=by
 simp only[aw,length_flatMap,dV,av,length_cons,length_map,Ol,length_nil,Nat.zero_add,ax];have c:((e4 (k+1)).map (λ i=>(S i).length+1+1)).sum=∑ i:J (k+1),((S i).length+2):=(by rw[<- Fin.sum_univ_def]);rw[c,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin];simp;omega
lemma aL{k:ℕ}(S:ao k)(i:J (k+1)):aw S=ay S i.val++av (S i)++(N::az S (i.val+1)):=by
 unfold aw ay az;have d:i.val<(e4 (k+1)).length:=(by simp;omega);have c:e4 (k+1)=(e4 (k+1)).take i.val++i::(e4 (k+1)).drop (i.val+1):=by
  conv_lhs=>rw[<- take_append_drop i.val (e4 (k+1)),dX d]
  simp
 conv_lhs=>rw[c]
 simp only[dS,dT,cons_append,nil_append,dR]
lemma aM{k:ℕ}(S:ao k)(m:ℕ):∃ ys,N::az S m=ys++[N]:=by
 unfold az;cases (e4 (k+1)).drop m using List.reverseRecOn with
 | nil=>exact ⟨[],rfl⟩
 | append_singleton us u=>exact ⟨N::(us.flatMap (λ j=>av (S j)++[N])++av (S u)),by simp[dS]⟩
lemma aN{k:ℕ}(S:ao k)(i:J (k+1))(l:E ee):ay (V S i l) i.val=ay S i.val:=by
 unfold ay;apply flatMap_congr;intro j r;rw[mem_take_iff_getElem] at r;rcases r with ⟨g,c,d⟩
 have w:g< i.val:=lt_of_lt_of_le c (Nat.min_le_left _ _);have e:j≠i:=λ h=>(by rw[<- d] at h;simp[Fin.ext_iff] at h;omega);simp[Vn e]
lemma aO{k:ℕ}(S:ao k)(i:J (k+1))(l:E ee):az (V S i l) (i.val+1)=az S (i.val+1):=by
 unfold az;apply flatMap_congr;intro j g;rw[mem_drop_iff_getElem] at g;rcases g with ⟨r,e,c⟩
 have d:j≠i:=λ h=>(by rw[<- c] at h;simp[Fin.ext_iff] at h;omega);simp[Vn d]
lemma aP(k n:ℕ):aw (au k n)=Z (n+1) (D Y)++[N]++(Z k [D Y,N]).flatten:=by
 unfold aw;have g:e4 (k+1)=0::(e4 (k+1)).drop 1:=by have w:=dX (l:=e4 (k+1)) (i:=0) (by simp);simp only[drop_zero] at w;simpa using w
 rw[g,dT];have j:av (au k n 0)++[N]=Z (n+1) (D Y)++[N]:=(by simp[av,au,Zs]);have c:((e4 (k+1)).drop 1).flatMap (λ i=>av (au k n i)++[N])=(Z k [D Y,N]).flatten:=by
  have d:∀ i ∈ (e4 (k+1)).drop 1,av (au k n i)++[N]=[D Y,N]:=by
   intro i z;rw[mem_drop_iff_getElem] at z;rcases z with ⟨L,y,e⟩
   have r:i≠0:=λ h=>(by rw[<- e] at h;simp[Fin.ext_iff] at h);simp[av,au,r]
  have F:∀(l:E (J (k+1))),(∀ i ∈ l,av (au k n i)++[N]=[D Y,N])->l.flatMap (λ i=>av (au k n i)++[N])=(Z l.length [D Y,N]).flatten:=by
   intro l C;induction l with
   | nil=>rfl
   | cons a as ih=>rw[dT,C a (mem_cons_self ..),ih (λ x hx=>C x (mem_cons_of_mem _ hx))];simp[Zs]
  rw[F _ d,length_drop,length_finRange];simp
 rw[j,c,dR]
lemma aQ(k n:ℕ):ax (au k n)=n:=by have h:=aK (au k n);rw[aP] at h;simp[length_flatten] at h;omega
lemma aR{k:ℕ}{Q:Type}(P:Q->an k Q){c₁ c₂:ap k Q}(h:aq P c₁=D c₂):ax c₂.2<=ax c₁.2+1:=by
 rcases c₁ with ⟨x,c⟩;simp only[aq] at h
 have d:∀(i:J (k+1)) (l:E ee),ax (V c i l)+(c i).length=ax c+l.length:=λ i l=>by
  dsimp[ax];rw[<- Finset.add_sum_erase _ _ (er i),<- Finset.add_sum_erase _ _ (er i)];have r:∑ j ∈ Finset.univ.erase i,(V c i l j).length=∑ j ∈ Finset.univ.erase i,(c j).length:=
   Finset.sum_congr rfl (λ j hj=>by simp[Vn (Finset.ne_of_mem_erase hj)])
  rw[r];simp only[Vs];omega
 cases g : P x with
 | halt=>simp[g] at h
 | goto _=>simp[g] at h;rcases h with rfl;dsimp;omega
 | push i b _=>simp[g] at h;rcases h with rfl;have:=d i (b::c i);dsimp;simp at this;omega
 | pop i _ _ _=>
  simp[g] at h;cases e : c i with
  | nil=>simp[e] at h;rcases h with rfl;dsimp;omega
  | cons b rest=>
   have w:=d i rest;rw[e] at w;simp at w;cases b<;>simp[e] at h<;>rcases h with rfl<;>dsimp<;>omega
inductive aS (k:ℕ) (Q:Type) where
 | init0 | initScan | initEmpty (rem:J (k+1))
 | goHome (q:Q) | exec (q:Q)
 | seek (q:Q) (rem:J (k+1))
 | shiftR (q:Q) (carry:A) | pullL (q:Q)
 | decSeek (rem:J (k+1))
deriving DecidableEq
instance {k:ℕ} {Q:Type}:eb (aS k Q):=⟨.init0⟩
abbrev aT(k:ℕ)(Q:Type):=ee ⊕ (ee × J (k+1)) ⊕ (J 3 × Q) ⊕ (Q × J (k+1)) ⊕ (Q × A)
def aU{k:ℕ}{Q:Type}:aS k Q->aT k Q
 | .init0=>.inl dO | .initScan=>.inl Y
 | .initEmpty r=>.inr (.inl (dO,r)) | .decSeek r=>.inr (.inl (Y,r))
 | .goHome q=>.inr (.inr (.inl (0,q))) | .exec q=>.inr (.inr (.inl (1,q))) | .pullL q=>.inr (.inr (.inl (2,q)))
 | .seek q r=>.inr (.inr (.inr (.inl (q,r)))) | .shiftR q c=>.inr (.inr (.inr (.inr (q,c))))
def aV{k:ℕ}{Q:Type}:aT k Q->aS k Q
 | .inl false=>.init0 | .inl true=>.initScan
 | .inr (.inl (false,r))=>.initEmpty r | .inr (.inl (true,r))=>.decSeek r
 | .inr (.inr (.inl (0,q)))=>.goHome q | .inr (.inr (.inl (1,q)))=>.exec q | .inr (.inr (.inl (2,q)))=>.pullL q
 | .inr (.inr (.inr (.inl (q,r))))=>.seek q r | .inr (.inr (.inr (.inr (q,c))))=>.shiftR q c
instance {k:ℕ} {Q:Type} [Fintype Q]:Fintype (aS k Q):=
 Fintype.ofEquiv (aT k Q) ⟨aV,aU,λ x=>by
  rcases x with b | ⟨b,r⟩ | ⟨i,q⟩ | ⟨q,r⟩ | ⟨q,c⟩
  . cases b<;>rfl
  . cases b<;>rfl
  . fin_cases i<;>rfl
  . rfl
  . rfl,λ x=>by cases x<;>rfl⟩
abbrev gS{Λ:Type*}(q:Λ):eu A Λ Unit:=.goto λ _ _=>q
abbrev mR{Λ:Type*}(s:eu A Λ Unit):eu A Λ Unit:=.move .right s
abbrev mL{Λ:Type*}(s:eu A Λ Unit):eu A Λ Unit:=.move .left s
abbrev wS{Λ:Type*}(a:A)(s:eu A Λ Unit):eu A Λ Unit:=.write (λ _ _=>a) s
abbrev aW{Λ:Type*}(qN qS:eu A Λ Unit):eu A Λ Unit:=ab qN qS qS
@[simp] lemma aX{c:Type*}(q:c)(T:Tape A):TM1.stepAux (gS q) () T=⟨D q,(),T⟩:=rfl
@[simp] lemma aY{c:Type*}(s:eu A c Unit)(T:Tape A):TM1.stepAux (mR s) () T=TM1.stepAux s () (T.move .right):=rfl
@[simp] lemma aZ{c:Type*}(s:eu A c Unit)(T:Tape A):TM1.stepAux (mL s) () T=TM1.stepAux s () (T.move .left):=rfl
@[simp] lemma b5{c:Type*}(a:A)(s:eu A c Unit)(T:Tape A):TM1.stepAux (wS a s) () T=TM1.stepAux s () (T.write a):=rfl
@[simp] lemma b6{c:Type*}(T:Tape A):TM1.stepAux (.halt:eu A c Unit) () T=⟨N,(),T⟩:=rfl
def b7{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q):aS k Q->eu A (aS k Q) Unit
 | .init0=>mL (wS (D Y) (gS .initScan))
 | .initScan=>aW (mR (gS (.initEmpty ⟨k,by omega⟩))) (mR (gS .initScan))
 | .initEmpty rem=>
   if h:rem.val=0 then mL (gS (.goHome default))
   else wS (D Y) (mR (mR (gS (.initEmpty ⟨rem.val - 1,by omega⟩))))
 | .goHome q=>aW (mL (aW (mR (mR (gS (.exec q)))) (gS (.goHome q)))) (mL (gS (.goHome q)))
 | .exec q=>match P q with
   | .goto q'=>gS (.exec q')
   | .push i _ _=>gS (.seek q i)
   | .pop i _ _ _=>gS (.seek q i)
   | .halt=>gS (.decSeek ⟨k,by omega⟩)
 | .seek q rem=>aW (if h:rem.val=0 then match P q with
    | .push _ b q'=>gS (.shiftR q' (D b))
    | .pop _ qE qF qT=>mL (ab .halt (mL (aW (mR (gS (.goHome qE))) (mR (gS (.pullL qF))))) (mL (aW (mR (gS (.goHome qE))) (mR (gS (.pullL qT))))))
    | _=>.halt
   else mR (gS (.seek q ⟨rem.val - 1,by omega⟩)))
   (mR (gS (.seek q rem)))
 | .shiftR q carry=>ab (match carry with
    | none=>mL (gS (.goHome q))
    | some b=>wS (D b) (mR (gS (.shiftR q N))))
   (wS carry (mR (gS (.shiftR q (D dO)))))
   (wS carry (mR (gS (.shiftR q (D Y)))))
 | .pullL q=>mR (ab (mR (ab (mL (mL (wS N (mL (gS (.goHome q)))))) (mL (mL (wS N (mR (wS (D dO) (mR (gS (.pullL q)))))))) (mL (mL (wS N (mR (wS (D Y) (mR (gS (.pullL q)))))))))) (mL (wS (D dO) (mR (gS (.pullL q))))) (mL (wS (D Y) (mR (gS (.pullL q))))))
 | .decSeek rem=>
   if h:rem.val=0 then mR .halt
   else aW (mR (gS (.decSeek ⟨rem.val - 1,by omega⟩))) (mR (gS (.decSeek rem)))
lemma b8{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(q:Q)(L:E A)(a:A)(R:E A)(d:aA (a::L++[N])):X (b7 P) (G (.goHome q) L (a::R)) (G (.exec q) [] (O L++a::R)) (L.length+2):=by
 let F:=b7 P;induction L generalizing a R with
 | nil=>
  cases a with
  | none=>cases d
  | some b=>
   have e:X F (G (.goHome q) [] (D b::R)) (G (.goHome q) [] (N::D b::R)) 1:=X.s (by cases b<;>simp[F,b7,G])
   have h:X F (G (.goHome q) [] (N::D b::R)) (G (.exec q) [] (D b::R)) 1:=by
    apply X.s;have j:a7 [N,N] (D b::R)=a7 [] (D b::R):=(by simp only[a7];congr 1;rw[show [N,N]=[N]++[N] from rfl,aa,a8]);simp[F,b7,G,j]
   simpa using (e.t h).m
 | cons c L ih=>
  cases a with
  | some b=>
   have e:X F (G (.goHome q) (c::L) (D b::R)) (G (.goHome q) L (c::D b::R)) 1:=X.s (by cases b<;>simp[F,b7,G])
   have g:=ih c (D b::R) (aH d);simp only[Oc,dR];exact (e.t g).m (by simp;omega)
  | none=>
   cases c with
   | none=>cases d
   | some b=>
    have e:X F (G (.goHome q) (D b::L) (N::R)) (G (.goHome q) L (D b::N::R)) 1:=X.s (by cases b<;>simp[F,b7,G])
    have g:=ih (D b) (N::R) (aH d);simp only[Oc,dR];exact (e.t g).m (by simp;omega)
lemma b9{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(n:ℕ):X (b7 P) (TM1.init ((Z n Y).map D)) (G (.exec default) [] (aw (au k n))) (2*n+4*k+10):=by
 let F:=b7 P;have j:TM1.init ((Z n Y).map D)=G (.init0:aS k Q) [] (Z n (D Y)):=(by simp[TM1.init,G,a7,Tape.mk₁,Tape.mk₂,Tape.mk'];rfl);have s0:X F (TM1.init ((Z n Y).map D)) (G .initScan [] (Z (n+1) (D Y))) 1:=(by rw[j];exact X.s (by simp[F,b7,G,Zs]));have s1:X F (G .initScan [] (Z (n+1) (D Y))) (G .initScan (Z (n+1) (D Y)) []) (n+1):=by
  have y:=am F .initScan (λ b L R=>by cases b<;>simp[F,b7,G]) (Z (n+1) Y) [] []
  rw[List.map_replicate,Or,append_nil,dW] at y;exact y
 have s2:X F (G .initScan (Z (n+1) (D Y)) []) (G (.initEmpty ⟨k,by omega⟩) (N::Z (n+1) (D Y)) []) 1:=X.s (by simp[F,b7,G]);have g:∀(r:ℕ) (hr:r<=k) (L:E A),X F (G (.initEmpty ⟨r,by omega⟩) L []) (G (.initEmpty ⟨0,by omega⟩) ((Z r [D Y,N]).flatten.reverse++L) []) r:=by
  intro r;induction r with
  | zero=>intro _ L;simpa using X.refl F _
  | succ r ih=>
   intro hr L;have y:X F (G (.initEmpty ⟨r+1,by omega⟩) L []) (G (.initEmpty ⟨r,by omega⟩) (N::D Y::L) []) 1:=X.s (by simp[F,b7,G]);have S:=ih (by omega) (N::D Y::L);have z:(Z r [D Y,N]).flatten.reverse++N::D Y::L=(Z (r+1) [D Y,N]).flatten.reverse++L:=(by simp[Zs]);rw[z] at S;exact (y.t S).m
 have s3:=g k le_rfl (N::Z (n+1) (D Y));let c:=(Z k [D Y,N]).flatten.reverse++N::Z (n+1) (D Y);have e:(O c)=aw (au k n):=(by dsimp[c];rw[Oa,Ov,Oc,Or];simp[aP]);have d:c≠[]:=by intro h;have:=e5 List.length h;simp[c] at this
 have s4:X F (G (.initEmpty ⟨0,by omega⟩) c []) (G (.goHome default) c.tail [c.head d]) 1:=by
  apply X.s;rcases exists_cons_of_ne_nil d with ⟨x,xs,M⟩
  simp[F,b7,G,M]
 have C:aA (c.head d::c.tail++[N]):=(by rw[cons_head_tail d,<- Ov c,e];exact aI _);have W:=b8 P default c.tail (c.head d) [] C;have w:c.tail.reverse++[c.head d]=aw (au k n):=(by rw[<- e,<- Oc,cons_head_tail d]);rw[w] at W;have h0:c.tail.length<=n+2*k+1:=by have:c.length=2*k+n+2:=(by simp[c,length_flatten];omega);simp[this];omega
 exact (s0.t (s1.t (s2.t (s3.t (s4.t W))))).m
lemma ba{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(S:ao k)(mk:J (k+1)->aS k Q)(x:∀(r:J (k+1)) (b:ee) (L R:E A),0< r.val->TM1.step (b7 P) (G (mk r) L (D b::R))=D (G (mk r) (D b::L) R))(y:∀(r:ℕ) (W:r+1< k+1) (L R:E A),TM1.step (b7 P) (G (mk ⟨r+1,W⟩) L (N::R))=D (G (mk ⟨r,by omega⟩) (N::L) R))(c m:ℕ)(F:m+c< k+1):X (b7 P) (G (mk ⟨c,by omega⟩) (O (ay S m)) (((e4 (k+1)).drop m).flatMap (λ j=>av (S j)++[N]))) (G (mk ⟨0,Nat.zero_lt_succ k⟩) (O (ay S (m+c))) (((e4 (k+1)).drop (m+c)).flatMap (λ j=>av (S j)++[N]))) ((((e4 (k+1)).drop m).take c).flatMap (λ j=>av (S j)++[N])).length:=by
 induction c generalizing m with
 | zero=>simpa using X.refl (b7 P) _
 | succ c ih=>
  let e:J (k+1):=⟨m,by omega⟩;have d:(e4 (k+1)).drop m=e::(e4 (k+1)).drop (m+1):=(by rw[dX (by simp;omega)];simp[e]);have g:=am (b7 P) (mk ⟨c+1,by omega⟩) (λ b L R=>x _ b L R (by simp)) (Y::O (S e)) (O (ay S m)) (N::((e4 (k+1)).drop (m+1)).flatMap (λ j=>av (S j)++[N]));have h:X (b7 P) (G (mk ⟨c+1,by omega⟩) (O (av (S e))++O (ay S m)) (N::((e4 (k+1)).drop (m+1)).flatMap (λ j=>av (S j)++[N]))) (G (mk ⟨c,by omega⟩) (O (ay S (m+1))) (((e4 (k+1)).drop (m+1)).flatMap (λ j=>av (S j)++[N]))) 1:=by
   apply X.s;have w:ay S (m+1)=ay S m++av (S e)++[N]:=(by unfold ay;rw[take_succ_eq_append_getElem (by simp;omega),dS,flatMap_singleton];simp[e]);rw[y c (by omega)];congr 3;rw[w];simp
  have z:(((e4 (k+1)).drop m).take (c+1)).flatMap (λ j=>av (S j)++[N])=(av (S e)++[N])++(((e4 (k+1)).drop (m+1)).take c).flatMap (λ j=>av (S j)++[N]):=(by rw[d,take_succ_cons,dT]);have M:X (b7 P) (G (mk ⟨c+1,by omega⟩) (O (ay S m)) (((e4 (k+1)).drop m).flatMap (λ j=>av (S j)++[N]))) (G (mk ⟨c,by omega⟩) (O (ay S (m+1))) (((e4 (k+1)).drop (m+1)).flatMap (λ j=>av (S j)++[N]))) ((S e).length+2):=(by rw[d,dT];simpa[av,dR] using (g.t h).m (by simp));have C:=ih (m+1) (by omega);simp only[Nat.add_assoc,ei 1 c] at C;exact (M.t C).m (by rw[z];simp[av];omega)
lemma bb{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(q:Q)(S:ao k)(i:J (k+1)):X (b7 P) (G (.seek q i) [] (aw S)) (G (.seek q ⟨0,by omega⟩) (O (av (S i))++O (ay S i.val)) (N::az S (i.val+1))) ((ay S i.val).length+(S i).length+1):=by
 have e:=ba P S (.seek q)
  (λ r b L R _=>by cases b<;>simp[b7,G])
  (λ r hr L R=>by simp[b7,G]) i.val 0 (by omega)
 have c:(e4 (k+1)).drop i.val=i::(e4 (k+1)).drop (i.val+1):=(by rw[dX (by simp[i.isLt])];simp[Fin.eta]);have g:=am (b7 P) (.seek q ⟨0,by omega⟩)
  (λ b L R=>by cases b<;>simp[b7,G])
  (Y::O (S i)) (O (ay S i.val)) (N::az S (i.val+1))
 have d:X (b7 P) (G (.seek q i) [] (aw S)) (G (.seek q ⟨0,by omega⟩) (O (ay S i.val)) (av (S i)++N::az S (i.val+1))) (ay S i.val).length:=(by simpa[ay,aw,c,dT,az,dR] using e);simpa[av,dR] using (d.t g).m (by simp;omega)
lemma bc{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(q:Q)(d L:E A)(c:A)(g:aA (c::d++[N])):X (b7 P) (G (.shiftR q c) L (d++[N])) (G (.goHome q) ((O (c::d)).tail++L) [(O (c::d)).head (by simp),N]) (d.length+2):=by
 let F:=b7 P;induction d generalizing L c with
 | nil=>
  cases c with
  | none=>cases g
  | some b=>
   have z:X F (G (.shiftR q (D b)) L [N]) (G (.shiftR q N) (D b::L) []) 1:=X.s (by simp[F,b7,G]);have C:X F (G (.shiftR q N) (D b::L) []) (G (.goHome q) L [D b,N]) 1:=by
    apply X.s;have h:a7 L [D b]=a7 L [D b,N]:=(by simp only[a7];congr 1;exact (aa [D b]).symm);simp[F,b7,G,h]
   simpa using (z.t C).m
 | cons x d ih=>
  have e:X F (G (.shiftR q c) L (x::d++[N])) (G (.shiftR q x) (c::L) (d++[N])) 1:=by
   apply X.s;cases x with
   | none=>
    cases c with
    | none=>cases g
    | some b=>simp[F,b7,G]
   | some b=>cases b<;>simp[F,b7,G]
  have w:=ih (c::L) x (aH g);have h:(O (c::x::d))=O (x::d)++[c]:=(by simp);rcases exists_cons_of_ne_nil (l:=O (x::d)) (by simp) with ⟨y,ys,heq⟩
  have j:(O (x::d)).head (by simp)=(O (c::x::d)).head (by simp):=(by simp[h,heq]);have r:(O (x::d)).tail++(c::L)=(O (c::x::d)).tail++L:=(by simp[h,heq]);rw[j,r] at w;exact (e.t w).m (by simp;omega)
lemma bd{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(q:Q)(n:ℕ):∀(c L:E A) (a x:A),c.length<=n->aA (c++[N])->X (b7 P) (G (.pullL q) (a::L) (x::c++[N])) (G (.goHome q) ((O (a::c)).tail++L) [(O (a::c)).head (by simp),N]) (c.length+1):=by
 let F:=b7 P;have h:∀ L a x,X F (G (.pullL q) (a::L) (x::[N])) (G (.goHome q) L [a,N]) 1:=λ L a x=>by
  apply X.s;have C:a7 L [a]=a7 L [a,N]:=(by simp only[a7];congr 1;exact (aa [a]).symm);have R:a7 (a::L) [N,N]=a7 (a::L) []:=(by simp only[a7];congr 1;rw[show [N,N]=[N]++[N] from rfl,aa,a8]);simp[F,b7,G,R,C]
 have j:∀(pre c L:E A) (y:A),(O (y::c)).head (by simp)=(O (pre++(y::c))).head (by simp)/\
   (O (y::c)).tail++(O pre++L)=(O (pre++(y::c))).tail++L:=λ pre c L y=>by
  have C:(O (pre++(y::c)))=O (y::c)++O pre:=(by simp);rcases exists_cons_of_ne_nil (l:=O (y::c)) (by simp) with ⟨u,us,heq⟩
  exact ⟨by simp[C,heq],by simp[C,heq]⟩
 induction n with
 | zero=>
  intro c L a x d _;cases c with | cons _ _=>simp at d | nil=>exact h L a x
 | succ n ih=>
  intro c L a x d g;cases c with
  | nil=>exact h L a x
  | cons y c=>
   cases y with
   | some b=>
    have M:X F (G (.pullL q) (a::L) (x::D b::c++[N])) (G (.pullL q) (D b::a::L) (D b::c++[N])) 1:=X.s (by cases b<;>simp[F,b7,G])
    have w:=ih c (a::L) (D b) (D b) (by simp at d;omega) (aH g);obtain ⟨r,e⟩:=j [a] c L (D b);rw[show (O [a])++L=a::L from rfl] at e;rw[r,e] at w;exact (M.t w).m (by simp;omega)
   | none=>
    cases c with
    | nil=>cases g
    | cons z c=>
     cases z with
     | none=>cases g
     | some b=>
      have M:X F (G (.pullL q) (a::L) (x::N::D b::c++[N])) (G (.pullL q) (D b::N::a::L) (D b::c++[N])) 1:=X.s (by cases b<;>simp[F,b7,G])
      have w:=ih c (N::a::L) (D b) (D b) (by simp at d;omega) (aH (aH g));obtain ⟨r,e⟩:=j [a,N] c L (D b);rw[show (O [a,N])++L=N::a::L from rfl] at e;rw[r,e] at w;exact (M.t w).m (by simp;omega)
lemma be{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(q:Q)(g:ao k)(L c:E A)(a:A)(e:aw g=O L++(a::c++[N])):X (b7 P) (G (.goHome q) ((O (a::c)).tail++L) [(O (a::c)).head (by simp),N]) (G (.exec q) [] (aw g)) (L.length+c.length+2):=by
 have d:(O (a::c))≠[]:=(by simp);have w:(O (a::c)).head d::((O (a::c)).tail++L)=(O (aw g)).tail:=(by rw[<- cons_append,cons_head_tail d,e,show a::c++[N]=(a::c)++[N] from rfl,<- append_assoc,Oa];simp);have x:(O ((O (a::c)).tail++L))++[(O (a::c)).head d,N]=aw g:=by
  rcases exists_cons_of_ne_nil d with ⟨u,C,j⟩
  have y:(O C)++[u]=a::c:=(by rw[<- Oc,<- j,Ov]);simp only[j,List.head_cons,List.tail_cons];rw[e,show a::c++[N]=(a::c)++[N] from rfl,<- y];simp
 have h:aA ((O (a::c)).head d::((O (a::c)).tail++L)++[N]):=by
  rw[w];apply aH (a:=N);have z:(O (aw g))=N::(O (aw g)).tail:=(by rw[e,show a::c++[N]=(a::c)++[N] from rfl,<- append_assoc,Oa];simp);rw[<- cons_append,<- z];exact aI _
 have r:=b8 P q ((O (a::c)).tail++L) ((O (a::c)).head d) [N] h;rw[x] at r;exact r.m (by simp;omega)
lemma bg{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(c₁ c₂:ap k Q)(g:aq P c₁=D c₂):X (b7 P) (G (.exec c₁.1) [] (aw c₁.2)) (G (.exec c₂.1) [] (aw c₂.2)) (3*(aw c₁.2).length+10):=by
 let F:=b7 P;rcases c₁ with ⟨W,c⟩;simp only[aq] at g
 cases S : P W with
 | halt=>simp[S] at g
 | goto q'=>
  simp[S] at g;rcases g with rfl
  exact (X.s (by simp[F,b7,G,S])).m
 | push i b q'=>
  simp[S] at g;rcases g with rfl
  have s0:X F (G (.exec W) [] (aw c)) (G (.seek W i) [] (aw c)) 1:=X.s (by simp[F,b7,G,S]);have s1:=bb P W c i;let e:=O (av (c i))++O (ay c i.val);let d:=N::az c (i.val+1);have s2:X F (G (.seek W ⟨0,by omega⟩) e d) (G (.shiftR q' (D b)) e d) 1:=X.s (by simp[F,b7,G,d,S]);rcases aM c (i.val+1) with ⟨z,M⟩
  have h:aw (V c i (b::c i))=O e++(D b::z++[N]):=(by rw[aL _ i,aN,aO,Vs,show N::az c (i.val+1)=z++[N] from M];simp[e,av]);have hnnR:aA (D b::z++[N]):=aJ (u:=O e) (by rw[<- h];exact aG _);have s3:=bc P q' z e (D b) hnnR;rw[<- show d=z++[N] from M] at s3;have s4:=be P q' (V c i (b::c i)) e z (D b) h;have y:(aw c).length=(ay c i.val).length+(c i).length+1+(z.length+1):=(by rw[aL c i,show N::az c (i.val+1)=z++[N] from M];simp[av];omega);exact (s0.t (s1.t (s2.t (s3.t s4)))).m (by simp[e,av,y];omega)
 | pop i qE qF qT=>
  simp[S] at g;have s0:X F (G (.exec W) [] (aw c)) (G (.seek W i) [] (aw c)) 1:=X.s (by simp[F,b7,G,S]);have s1:=bb P W c i;let e:=O (av (c i))++O (ay c i.val);let d:=N::az c (i.val+1);have y:(aw c).length=(ay c i.val).length+(c i).length+1+d.length:=(by rw[aL c i];simp[av,d];omega);cases L : c i with
  | nil=>
   simp[L] at g;rcases g with rfl
   have hpreN:(O (ay c i.val))=[]\/∃ Lp,O (ay c i.val)=N::Lp:=by
    cases hsp : (e4 (k+1)).take i.val using List.reverseRecOn with
    | nil=>left;simp[ay,hsp]
    | append_singleton xs x=>right;exact ⟨O (av (c x))++O (xs.flatMap (λ j=>av (c j)++[N])),by simp[ay,hsp,dS]⟩
   have s2:X F (G (.seek W ⟨0,by omega⟩) e d) (G (.goHome qE) (O (ay c i.val)) (D Y::d)) 1:=by
    apply X.s;have hLm:e=D Y::O (ay c i.val):=(by simp[e,L,av]);rw[hLm];rcases hpreN with h0 | ⟨Lp,hLp⟩
    . rw[h0];have hn:a7 [N] (D Y::d)=a7 [] (D Y::d):=by simp only[a7];congr 1;exact a8
      simp[F,b7,G,d,S,hn]
    . rw[hLp];simp[F,b7,G,d,S]
   have hnnH:aA (D Y::O (ay c i.val)++[N]):=by have h1:aw c=ay c i.val++[D Y]++d:=(by rw[aL c i];simp[L,av,d]);have h2:=aI c;rw[h1,Oa,Oa] at h2;exact aJ (u:=O d) (by simpa[dR] using h2)
   have s3:=b8 P qE (O (ay c i.val)) (D Y) d hnnH;have hEq:(O (O (ay c i.val)))++D Y::d=aw c:=(by rw[Ov,aL c i];simp[L,av,d]);rw[hEq] at s3;exact (s0.t (s1.t (s2.t s3))).m (by simp[y];omega)
  | cons b rest=>
   have hLm:e=D b::((rest.map D++[D Y])++O (ay c i.val)):=(by simp[e,L,av]);let r:=(rest.map D++[D Y])++O (ay c i.val);have C:∃ a Lr,r=D a::Lr:=by
    cases rest with | nil=>exact ⟨Y,O (ay c i.val),rfl⟩ | cons b' _=>exact ⟨b',_,rfl⟩
   rcases C with ⟨a,Lr,hLr⟩
   let w:=if b then qT else qF;have hc2:c₂=(w,V c i rest):=by cases b<;>simp[L] at g<;>rcases g with rfl<;>rfl
   subst hc2;have s2:X F (G (.seek W ⟨0,by omega⟩) e d) (G (.pullL w) (D a::Lr) (D b::d)) 1:=by
    apply X.s;rw[hLm];change TM1.step F (G (.seek W ⟨0,by omega⟩) (D b::r) d)=_;rw[hLr];cases b<;>cases a<;>simp[F,b7,G,d,S,w]
   rcases aM c (i.val+1) with ⟨z,M⟩
   have h:aw (V c i rest)=O Lr++(D a::z++[N]):=by rw[aL _ i,aN,aO,Vs];have hlr:(O r)=ay c i.val++av rest:=(by simp[r,av,map_reverse]);rw[<- hlr,hLr,show N::az c (i.val+1)=z++[N] from M];simp
   have hnnY:aA (z++[N]):=aJ (u:=O Lr++[D a]) (by simp only[dR,cons_append,nil_append];rw[<- cons_append,<- h];exact aG _);have s3:=bd P w z.length z Lr (D a) (D b) le_rfl hnnY;rw[cons_append,<- show d=z++[N] from M] at s3;have s4:=be P w (V c i rest) Lr z (D a) h;have hLrLen:Lr.length+1=(ay c i.val).length+rest.length+1:=by have:=e5 List.length hLr;simp[r] at this;omega
   have R:d.length=z.length+1:=(by rw[show d=z++[N] from M];simp);exact (s0.t (s1.t (s2.t (s3.t s4)))).m (by simp[y,L,R] at*;omega)
lemma bh{k:ℕ}{Q:Type}[eb Q](P:Q->an k Q)(d:Q)(c:ao k)(e:e7)(h:P d=.halt)(j:(O (c (Fin.last k)))=e):∃ T_end:Tape A,T_end.right₀=ef (e.map D)/\ X (b7 P) (G (.exec d) [] (aw c)) ⟨N,(),T_end⟩ ((aw c).length+3):=by
 let F:=b7 P;have y:X F (G (.exec d) [] (aw c)) (G (.decSeek ⟨k,by omega⟩) [] (aw c)) 1:=X.s (by simp[F,b7,G,h]);have z:=ba P c .decSeek
  (λ r b L R hr=>by cases b<;>simp[b7,G,Nat.ne_of_gt hr])
  (λ r hr L R=>by simp[b7,G]) k 0 (by omega)
 have g:(e4 (k+1)).drop k=[Fin.last k]:=(by rw[dX (by simp),drop_eq_nil_of_le (by simp)];simp[Fin.last]);have w:X F (G (.decSeek ⟨k,by omega⟩) [] (aw c)) (G (.decSeek ⟨0,by omega⟩) (O (ay c k)) (D Y::e.map D++[N])) (ay c k).length:=(by rw[<- j];simpa[F,ay,aw,g,av,dR] using z);have C:X F (G (.decSeek ⟨0,by omega⟩) (O (ay c k)) (D Y::e.map D++[N])) ⟨N,(),a7 (D Y::O (ay c k)) (e.map D++[N])⟩ 1:=X.s (by simp[F,b7,G]);refine ⟨a7 (D Y::O (ay c k)) (e.map D++[N]),by simp[a7,Tape.mk'_right₀,aa],?_⟩
 have x:(ay c k).length<=(aw c).length:=(by rw[aL c (Fin.last k)];simp[Fin.last]);exact (y.t (w.t C)).m
theorem bi{k:ℕ}{Q:Type}[Fintype Q][ec Q][eb Q](P:Q->an k Q):∃ (s C:ℕ) (M:ea s),∀(n t:ℕ) (j:e7),(∃ (c:Q) (d:ao k),ar P (default,au k n) (c,d) t/\ P c=.halt/\(O (d (Fin.last k)))=j)->OutputsWithin M (Z n Y) j (C*(n+t+k+5)^2+C):=by
 obtain ⟨s,C0,M,R⟩:=a6 (b7 P);refine ⟨s,10*C0+1,M,λ n t j ⟨c,d,hP,hPhalt,hPout⟩=>?_⟩
 have w:=b9 P n;rcases hP with ⟨mP,hmP,h0⟩
 have x:∀ m c₁ c₂,(λ v=>v.bind (aq P))^[m] (D c₁)=D c₂->ax c₂.2<=ax c₁.2+m/\ X (b7 P) (G (.exec c₁.1) [] (aw c₁.2)) (G (.exec c₂.1) [] (aw c₂.2)) (m*(3*(ax c₁.2+m+2*(k+1))+10)):=by
  intro m;induction m with
  | zero=>intro c₁ c₂ h;simp only[dZ,eo] at h;subst h;exact ⟨le_rfl,by simpa using X.refl _ _⟩
  | succ m ih=>
   intro c₁ c₂ h;rw[dY] at h;cases L : aq P c₁ with
   | none=>
    simp only[ep,L] at h;rw[a0] at h;cases h
   | some cMid=>simp only[ep,L] at h;have h2:=aR P L;obtain ⟨h3,S⟩:=ih cMid c₂ h;refine ⟨by omega,((bg P c₁ cMid L).t S).m (by rw[aK];nlinarith)⟩
 obtain ⟨e,g⟩:=x mP (default,au k n) (c,d) h0;rw[aQ] at e g;obtain ⟨y,W,z⟩:=bh P c d j hPhalt hPout;have F:=R (Z n Y) j (10*(n+t+k+5)^2) ⟨(),y,(w.t (g.t z)).m (by rw[aK];dsimp only at e;nlinarith),W⟩;rcases F with ⟨z',⟨⟨⟨r,h1⟩,hle'⟩⟩,hz'h,hz'r⟩
 exact ⟨z',⟨⟨⟨r,h1⟩,le_trans hle' (by nlinarith)⟩⟩,hz'h,hz'r⟩
end Core
end BTM
section UQ
open Function List Finset
abbrev bj(n a:ℕ):=4*n+5*a+30
abbrev bk(n a:ℕ):=n+bj n a
lemma bl(n a:ℕ):bk n a=5*(n+a)+30:=by unfold bk bj;omega
lemma bm{n a r j:ℕ}(c:r<5:=by omega)(hj:j< n+a:=by omega):r*(n+a)+j< bk n a:=by rw[bl];have:(r+1)*(n+a)<=5*(n+a):=ej _ c;rw[eg,eh] at this;omega
def bW{n a:ℕ}(r:J 5)(j:J (n+a)):J (bk n a):=⟨r.val*(n+a)+j.val,bm r.isLt j.isLt⟩
def eW{n a:ℕ}(j:J 30):J (bk n a):=⟨5*(n+a)+j.val,by rw[bl];omega⟩
def gB{n a:ℕ}(z:e8 (bk n a))(r:J 5):e8 (n+a):=λ j=>z (bW r j)
def eZ{n a:ℕ}(z:e8 (bk n a)):Prop:=∀ j:J 30,z (eW j)=0
noncomputable def pA{n a:ℕ}(c:J 5->Amp (n+a)):Amp (bk n a):=
 λ z=>by classical exact if eZ z then ∏ r:J 5,c r (gB z r) else 0
lemma bn{W:ℕ}(c d:E (e6 W))(e:Amp W):runQ (c++d) e=runQ d (runQ c e):=by simp[runQ,foldl_append]
lemma bo{W:ℕ}(c t:J W)(y:e8 W):(QGate.CNOT c t).mat.mulVec (ket y)=ket (if c=t\/y c=0 then y else V y t (1 - y t)):=by
 classical funext z;change ∑ x:e8 W,controlled c t matX z x*ket y x=_
 rw[sum_eq_single y]
 . simp only[ket,ite_true,mul_one,controlled,ey]
   by_cases g : c=t
   . simp[g]
   . by_cases k : y c=0
     . have:(if z c=0 then (if z=y then (1:ℂ) else 0) else if ∀ j,j≠t->z j=y j then matX (z t) (y t) else 0)=if z=y then 1 else 0:=by
        by_cases d : z c=0
        . simp[d]
        . have w:z≠y:=λ h=>d (by rw[h,k])
          have S:¬ ∀ j,j≠t->z j=y j:=λ C=>d (by rw[C c g,k]);simp[d,w,S]
       simp[g,k,this]
     . have r:y c=1:=by generalize y c=v at k ⊢;fin_cases v<;>simp_all
       simp only[g,k,or_self,ite_false];by_cases d : z c=0
       . have w:z≠y:=λ h=>by rw[h,r] at d;cases d
         have e:z≠V y t (1 - y t):=λ h=>by have:=congrFun h c;simp[Vn g,r,d] at this
         simp[d,w,e]
       . simp only[d,ite_false]
         by_cases C : ∀ j,j≠t->z j=y j
         . rw[if_pos C]
           have L:matX (z t) (y t)=if z t=1 - y t then 1 else 0:=by generalize z t=u;generalize y t=v;fin_cases u<;>fin_cases v<;>rfl
           rw[L];have M:(z=V y t (1 - y t))<->(z t=1 - y t):=
            ⟨λ h=>by rw[h];simp,λ F=>funext λ j=>by
             by_cases R : j=t
             . subst R;simpa using F
             . simp[Vn R,C j R]⟩
           by_cases F : z t=1 - y t
           . rw[if_pos F,if_pos (M.mpr F)]
           . rw[if_neg F,if_neg (mt M.mp F)]
         . have e:z≠V y t (1 - y t):=λ h=>C λ j R=>by rw[h,Vn R]
           rw[if_neg C,if_neg e]
 . intro x _ hx;simp[ket,hx]
 . intro h;exact absurd (mem_univ y) h
def bp(n a r:ℕ)(c:r<5):(i:ℕ)->(d:i<=n:=by omega)->E (e6 (bk n a))
 | 0,_=>[]
 | i+1,d=>bp n a r c i++[QGate.CNOT ⟨i,by unfold bk bj;omega⟩ ⟨r*(n+a)+i,bm c⟩]
lemma bq(n a r:ℕ)(c:r<5)(i:ℕ)(d:i<=n:=by omega):(bp n a r c i d).length=i:=by
 induction i with | zero=>rfl | succ i ih=>simp[bp,ih]
def br(n a:ℕ):(k:ℕ)->(c:k<=4:=by omega)->E (e6 (bk n a))
 | 0,_=>[]
 | k+1,c=>br n a k++bp n a (k+1) (by omega) n le_rfl
lemma bt(n a k:ℕ)(c:k<=4:=by omega):(br n a k c).length=k*n:=by
 induction k with | zero=>simp[br] | succ k ih=>simp[br,ih,bq,Nat.succ_mul]
lemma bu{x:e7}{a r:ℕ}(h2:1<=r)(hr:r<5)(i:ℕ)(hi:i<=x.length)(y:e8 (bk x.length a))(M:∀ j:J x.length,y ⟨j.val,by unfold bk bj;omega⟩=initial x a ⟨j.val,by omega⟩)(R:∀(j:ℕ) (hj:j< i),y ⟨r*(x.length+a)+j,bm hr (by omega)⟩=0):runQ (bp x.length a r hr i hi) (ket y)=ket (λ u=>if h:r*(x.length+a)<=u.val/\u.val< r*(x.length+a)+i then initial x a ⟨u.val - r*(x.length+a),by omega⟩ else y u):=by
 induction i with
 | zero=>simp only[bp,runQ,foldl_nil];congr 1;funext u;rw[dif_neg (by omega)]
 | succ i ih=>
  rw[bp,bn,ih (by omega) M (λ j hj=>R j (by omega))];simp only[runQ,foldl_cons,foldl_nil,bo];congr 1;let w:=x.length+a;let c:J (bk x.length a):=⟨i,by unfold bk bj;omega⟩;let t:J (bk x.length a):=⟨r*w+i,bm hr (by omega)⟩;have k:w<=r*w:=Nat.le_mul_of_pos_left _ h2;have h1:c≠t:=λ h=>by have:=e5 Fin.val h;dsimp[c,t,w] at this k ⊢;omega
  let d:e8 (bk x.length a):=λ u=>if h:r*w<=u.val/\u.val< r*w+i then initial x a ⟨u.val - r*w,by omega⟩ else y u;change (if c=t\/d c=0 then d else V d t (1 - d t))=_;have z:d c=initial x a ⟨i,by omega⟩:=(by unfold d;rw[dif_neg (by dsimp[c,w] at k ⊢;omega)];exact M ⟨i,by omega⟩);have C:d t=0:=(by unfold d;rw[dif_neg (by dsimp[t];omega)];exact R i (by omega));funext u;by_cases g : u=t
  . subst g;rw[dif_pos (by dsimp[t,w];omega)]
    have F:(⟨t.val - r*w,by dsimp[t,w];omega⟩:J w)=⟨i,by omega⟩:=et (by dsimp[t,w];omega);by_cases S : d c=0
    . rw[if_pos (Or.inr S),C,F,<- z,S]
    . rw[if_neg (by push_neg;exact ⟨h1,S⟩),Vs,C,F,<- z]
      generalize d c=v at S ⊢;fin_cases v<;>simp_all
  . have huv:u.val≠r*w+i:=λ hv=>g (et hv)
    have e:(r*w<=u.val/\u.val< r*w+(i+1))<->(r*w<=u.val/\u.val< r*w+i):=(by omega);have L:(if c=t\/d c=0 then d else V d t (1 - d t)) u=d u:=by split_ifs<;>simp[Vn g]
    rw[L];unfold d;by_cases W : r*w<=u.val/\u.val< r*w+i
    . rw[dif_pos W,dif_pos (e.mpr W)]
    . rw[dif_neg W,dif_neg (mt e.mp W)]
def bv(n a:ℕ)(c:0< n+a)(d:J 5->e8 (n+a)):e8 (bk n a):=λ u=>if h:u.val<5*(n+a) then d ⟨u.val / (n+a),(Nat.div_lt_iff_lt_mul c).mpr h⟩ ⟨u.val % (n+a),Nat.mod_lt _ c⟩ else 0
lemma bw(n a:ℕ)(d:0< n+a)(e:J 5->e8 (n+a))(r:J 5):gB (bv n a d e) r=e r:=by
 funext j;unfold gB bv;have c:(bW (n:=n) (a:=a) r j).val<5*(n+a):=by simp only[bW];have:(r.val+1)*(n+a)<=5*(n+a):=ej _ r.isLt;rw[eg,eh] at this;omega
 rw[dif_pos c];congr 1
 . exact et (by simp only[bW];rw[ei,Nat.add_mul_div_right _ _ d,Nat.div_eq_of_lt j.isLt,Nat.zero_add])
 . exact et (by simp only[bW];rw[ei,Nat.add_mul_mod_self_right,en j.isLt])
lemma bx(n a:ℕ)(c:0< n+a)(d:J 5->e8 (n+a)):eZ (bv n a c d):=λ j=>
 dif_neg (by simp[eW])
lemma bz{n a:ℕ}(g:0< n+a){z:e8 (bk n a)}(e:eZ z):bv n a g (λ r=>gB z r)=z:=by
 funext u;simp only[bv];split_ifs with hu
 . simp only[gB,bW];congr 1;exact et (by dsimp;have:=Nat.div_add_mod u.val (n+a);rw[mul_comm] at this;exact this)
 . have c:u.val - 5*(n+a)<30:=by have:=u.isLt;unfold bk bj at this;omega
   have d:eW (n:=n) (a:=a) ⟨u.val - 5*(n+a),c⟩=u:=et (by simp[eW];omega);rw[<- d];exact (e _).symm
lemma bA{x:e7}{a:ℕ}(M:0< x.length+a):runQ (br x.length a 4 le_rfl) (ket (initial x (bj x.length a)))=pA (λ _=>ket (initial x a)):=by
 let w:=x.length+a;have F:∀(k:ℕ) (W:k<=4),runQ (br x.length a k W) (ket (initial x (bj x.length a)))=ket (λ u=>if h:u.val<(k+1)*w then initial x a ⟨u.val % w,Nat.mod_lt _ M⟩ else 0):=by
  intro k;induction k with
  | zero=>
   intro _;simp only[br,runQ,foldl_nil];congr 1;funext u;by_cases h : u.val<(0+1)*w
   . rw[dif_pos h];have y:u.val< w:=by simpa[w] using h
     simp only[w,en y,initial]
   . rw[dif_neg h];simp[initial,show ¬ u.val< x.length by simp[w] at h;omega]
  | succ k ih=>
   intro W;rw[br,bn,ih (by omega)];rw[bu (by omega) (by omega) x.length le_rfl]
   . congr 1;funext u
     by_cases y : (k+1)*w<=u.val/\u.val<(k+1)*w+x.length
     . have C:u.val<(k+1+1)*w:=by rw[eg,eh];omega
       rw[dif_pos y,dif_pos C];congr 1;apply et;dsimp[w];have R:u.val=(u.val - (k+1)*(x.length+a))+(k+1)*(x.length+a):=(by dsimp[w] at y;omega);conv_rhs=>rw[R,Nat.add_mul_mod_self_right]
       symm;exact en (by dsimp[w] at y;omega)
     . rw[dif_neg y]
       by_cases L : u.val<(k+1)*w
       . rw[dif_pos L,dif_pos (by rw[eg,eh];omega)]
       . rw[dif_neg L];by_cases C : u.val<(k+1+1)*w
         . rw[dif_pos C]
           have R:u.val=(u.val - (k+1)*w)+(k+1)*w:=(by omega);have e:u.val - (k+1)*w< w:=(by rw[eg,eh] at C;omega);have h0:x.length<=u.val % w:=(by rw[R,Nat.add_mul_mod_self_right,en e];dsimp[w] at y L C e ⊢;omega);simp[initial,show ¬ u.val % w< x.length by omega]
         . rw[dif_neg C]
   . intro j;rw[dif_pos (by have:w<=(k+1)*w:=Nat.le_mul_of_pos_left _ (by omega);dsimp[w] at this ⊢;omega)]
     congr 1;apply et;exact en (by dsimp[w];omega)
   . intro j hj;rw[dif_neg (by dsimp[w];omega)]
 rw[F 4 le_rfl];classical funext z;simp only[ket,pA]
 by_cases d : eZ z
 . rw[if_pos d]
   have g:(z=λ u=>if h:u.val<5*w then initial x a ⟨u.val % w,Nat.mod_lt _ M⟩ else 0)<->∀ r:J 5,gB z r=initial x a:=by have L:(λ u:J (bk x.length a)=>if h:u.val<5*w then initial x a ⟨u.val % w,Nat.mod_lt _ M⟩ else 0)=bv x.length a M (λ _=>initial x a):=rfl;rw[L];exact ⟨λ hz r=>by rw[hz,bw],λ c=>by rw[<- bz M d];congr 1;funext r;exact c r⟩
   by_cases c : ∀ r:J 5,gB z r=initial x a
   . rw[if_pos (g.mpr c)];symm;exact Finset.prod_eq_one (λ r _=>by simp[c r])
   . rw[if_neg (mt g.mp c)]
     have S:∃ r:J 5,gB z r≠initial x a:=(by by_contra h;push_neg at h;exact c h);rcases S with ⟨r,hr⟩;symm;exact Finset.prod_eq_zero (mem_univ r) (by simp[hr])
 . rw[if_neg d,if_neg λ hz=>d λ j=>by rw[hz];exact dif_neg (by simp[eW,w])]
def bB{w W:ℕ}(c:ℕ)(d:c+w<=W)(g:Nand w):Nand W:=⟨⟨c+g.a.val,by omega⟩,⟨c+g.b.val,by omega⟩,⟨c+g.dst.val,by omega⟩,λ h=>g.a_ne (et (by have:=e5 Fin.val h;dsimp at this;omega)),λ h=>g.b_ne (et (by have:=e5 Fin.val h;dsimp at this;omega))⟩
def bC{w W:ℕ}(off:ℕ)(hoff:off+w<=W):e6 w->e6 W
 | .rnand g=>.rnand (bB off hoff g)
 | .H q=>.H ⟨off+q.val,by omega⟩ | .T q=>.T ⟨off+q.val,by omega⟩
 | .CNOT c t=>.CNOT ⟨off+c.val,by omega⟩ ⟨off+t.val,by omega⟩
def bD(n a:ℕ)(c:E (e6 (n+a))):(k:ℕ)->(d:k<=5:=by omega)->E (e6 (bk n a))
 | 0,_=>[]
 | k+1,d=>bD n a c k++c.map (bC (k*(n+a)) (by
   rw[bl];have:(k+1)*(n+a)<=5*(n+a):=ej _ d;rw[eg,eh] at this;omega))
lemma bE(n a:ℕ)(c:E (e6 (n+a)))(k:ℕ)(d:k<=5:=by omega):(bD n a c k d).length=k*c.length:=by
 induction k with | zero=>simp[bD] | succ k ih=>simp[bD,ih,Nat.succ_mul]
def bF{n a:ℕ}(z:e8 (bk n a))(c:J 5)(d:e8 (n+a)):e8 (bk n a):=λ u=>if h:c.val*(n+a)<=u.val/\u.val<(c.val+1)*(n+a) then d ⟨u.val - c.val*(n+a),by rw[eg,eh] at h;omega⟩ else z u
lemma bG{n a:ℕ}(z:e8 (bk n a))(c:J 5)(d:e8 (n+a)):gB (bF z c d) c=d:=by funext j;unfold gB bF;rw[dif_pos (by simp only[bW,eg,eh];omega)];congr 1;exact et (by simp[bW])
lemma bH{n a:ℕ}(z:e8 (bk n a)){c r:J 5}(d:r≠c)(e:e8 (n+a)):gB (bF z c e) r=gB z r:=by
 funext j;unfold gB bF;rw[dif_neg];simp only[bW];intro ⟨h1,h2⟩;rcases lt_or_gt_of_ne (λ h=>d (et h)) with hlt | hgt
 . have:(r.val+1)*(n+a)<=c.val*(n+a):=ej _ hlt
   rw[eg,eh] at this;omega
 . have:(c.val+1)*(n+a)<=r.val*(n+a):=ej _ hgt;omega
lemma bI{n a:ℕ}(z:e8 (bk n a))(c:J 5)(d:e8 (n+a)):eZ (bF z c d)<->eZ z:=
 forall_congr' λ j=>by unfold bF;rw[dif_neg (by simp only[eW];have:(c.val+1)*(n+a)<=5*(n+a):=ej _ c.isLt;omega)]
lemma bJ{n a:ℕ}(c:J 5)(x:c.val*(n+a)+(n+a)<=bk n a)(q:J (n+a))(M:Matrix (J 2) (J 2) ℂ)(z y:e8 (bk n a)):onQubit (⟨c.val*(n+a)+q.val,by omega⟩:J (bk n a)) M z y=if (∀ u,¬ (c.val*(n+a)<=u.val/\u.val<(c.val+1)*(n+a))->z u=y u) then onQubit q M (gB z c) (gB y c) else 0:=by
 let d:=c.val*(n+a);simp only[onQubit,ey];by_cases e : ∀ u,¬ (d<=u.val/\u.val<(c.val+1)*(n+a))->z u=y u
 . rw[if_pos e]
   have g:(∀ u,u≠⟨d+q.val,by omega⟩->z u=y u)<->(∀ j:J (n+a),j≠q->gB z c j=gB y c j):=⟨λ h j r=>h (bW c j) (λ heq=>r (et (by have:=e5 Fin.val heq;simp only[bW,d] at this;omega))),
     λ h u hu=>by
      by_cases k : d<=u.val/\u.val<(c.val+1)*(n+a)
      . have r:u=bW c ⟨u.val - d,by rw[eg,eh] at k;omega⟩:=et (by simp only[bW,d];omega)
        rw[r];exact h _ (λ heq=>hu (by rw[r,heq];rfl))
      . exact e u k⟩
   have C:(⟨d+q.val,by omega⟩:J (bk n a))=bW c q:=rfl;by_cases w : ∀ j:J (n+a),j≠q->gB z c j=gB y c j
   . rw[if_pos (g.mpr w),if_pos w,C];rfl
   . rw[if_neg (mt g.mp w),if_neg w]
 . rw[if_neg e,if_neg (λ h=>e λ u hu=>h u λ heq=>hu (by rw[heq];simp only[d,eg,eh];omega))]
lemma bK{n a:ℕ}(d:J 5)(x:d.val*(n+a)+(n+a)<=bk n a)(g:e6 (n+a))(z y:e8 (bk n a)):(bC (d.val*(n+a)) x g).mat z y=if (∀ u,¬ (d.val*(n+a)<=u.val/\u.val<(d.val+1)*(n+a))->z u=y u) then g.mat (gB z d) (gB y d) else 0:=by
 let e:=d.val*(n+a);let r:J (bk n a)->Prop:=λ u=>e<=u.val/\u.val<(d.val+1)*(n+a);have F:∀ u:J (bk n a),r u->∃ j:J (n+a),u=bW d j:=λ u hu=>
  ⟨⟨u.val - e,by dsimp[r] at hu;rw[eg,eh] at hu;omega⟩,et (by simp only[bW,e];omega)⟩
 cases g with
 | H q=>exact bJ d x q matH z y
 | T q=>exact bJ d x q matT z y
 | CNOT c t=>
  simp only[bC,QGate.mat,Gate.mat,controlled,ey];have h1:(⟨e+c.val,by omega⟩:J (bk n a))=⟨e+t.val,by omega⟩<->c=t:=
   ⟨λ h=>et (by have:=e5 Fin.val h;dsimp at this;omega),λ h=>by subst h;rfl⟩
  by_cases k : ∀ u,¬ r u->z u=y u
  . rw[if_pos k]
    have C:(∀ u,u≠⟨e+t.val,by omega⟩->z u=y u)<->(∀ j:J (n+a),j≠t->gB z d j=gB y d j):=⟨λ h j M=>h (bW d j) (λ heq=>M (et (by have:=e5 Fin.val heq;simp only[bW,e] at this;omega))),
      λ h u hu=>by
       by_cases w : r u
       . rcases F u w with ⟨j,rfl⟩;exact h j (λ M=>hu (by subst M;rfl))
       . exact k u w⟩
    have h2:(z=y)<->(gB z d=gB y d):=
     ⟨λ h=>by subst h;rfl,λ w=>funext λ u=>by
      by_cases h : r u
      . rcases F u h with ⟨j,rfl⟩;exact congrFun w j
      . exact k u h⟩
    have hc:z ⟨e+c.val,by omega⟩=gB z d c:=rfl;have ht1:z ⟨e+t.val,by omega⟩=gB z d t:=rfl;have ht2:y ⟨e+t.val,by omega⟩=gB y d t:=rfl;by_cases L : c=t
    . rw[if_pos (h1.mpr L),if_pos L];simp only[h2]
    . rw[if_neg (mt h1.mp L),if_neg L,hc]
      by_cases R : gB z d c=0
      . rw[if_pos R,if_pos R];simp only[h2]
      . rw[if_neg R,if_neg R,ht1,ht2]
        by_cases hp : ∀ j:J (n+a),j≠t->gB z d j=gB y d j
        . rw[if_pos (C.mpr hp),if_pos hp]
        . rw[if_neg (mt C.mp hp),if_neg hp]
  . rw[if_neg k]
    have hne:z≠y:=λ h=>k λ u _=>congrFun h u;have h3:¬ ∀ u,u≠⟨e+t.val,by omega⟩->z u=y u:=λ h=>k λ u hu=>h u λ heq=>hu (by rw[heq];simp only[r,e,eg,eh];omega);simp only[hne,ite_false,h3];split_ifs<;>rfl
 | rnand g=>
  simp only[bC,QGate.mat,ey,ket,Nand.perm];change (if z=(bB e x g).toggle y then (1:ℂ) else 0)=if ∀ u,¬ r u->z u=y u then (if gB z d=g.toggle (gB y d) then 1 else 0) else 0;have S:∀ u,¬ r u->u≠(bB e x g).dst:=λ u hu heq=>hu (by rw[heq];simp only[r,bB,e,eg,eh];omega);have W:∀ j:J (n+a),j≠g.dst->bW d j≠(bB e x g).dst:=λ j M heq=>M (et (by have:=e5 Fin.val heq;simp only[bW,bB,e] at this;omega));have C:(z=(bB e x g).toggle y)<->((∀ u,¬ r u->z u=y u)/\gB z d=g.toggle (gB y d)):=by
   constructor
   . intro h;subst h
     refine ⟨λ u hu=>by simp[Nand.toggle,Vn (S u hu)],funext λ j=>by
      by_cases M : j=g.dst
      . subst M;simp[gB,Nand.toggle,Nand.value,bB,bW,e]
      . simp[gB,Nand.toggle,Vn M,Vn (W j M)]⟩
   . rintro ⟨k,w⟩;funext u
     by_cases h : r u
     . rcases F u h with ⟨j,rfl⟩;have M:=congrFun w j
       by_cases h0 : j=g.dst
       . subst h0;simpa[gB,Nand.toggle,Nand.value,bB,bW,e] using M
       . simpa[gB,Nand.toggle,Vn h0,Vn (W j h0)] using M
     . rw[k u h];simp[Nand.toggle,Vn (S u h)]
  by_cases k : ∀ u,¬ r u->z u=y u
  . rw[if_pos k]
    by_cases w : gB z d=g.toggle (gB y d)
    . rw[if_pos (C.mpr ⟨k,w⟩),if_pos w]
    . rw[if_neg (λ h=>w (C.mp h).2),if_neg w]
  . rw[if_neg k,if_neg (λ h=>k (C.mp h).1)]
lemma bL{n a:ℕ}(c:J 5)(e:c.val*(n+a)+(n+a)<=bk n a)(g:e6 (n+a))(d:J 5->Amp (n+a)):(bC (c.val*(n+a)) e g).mat.mulVec (pA d)=pA (V d c (g.mat.mulVec (d c))):=by
 classical funext z;let M:=(bC (c.val*(n+a)) e g).mat
 change ∑ y:e8 (bk n a),M z y*pA d y=_;have w:∑ y:e8 (bk n a),M z y*pA d y=∑ y ∈ Finset.univ.image (bF z c),M z y*pA d y:=by
  symm;apply sum_subset (subset_univ _);intro y _ C;rw[show M z y=_ from bK c e g z y,if_neg (λ hout=>C (mem_image.mpr ⟨gB y c,mem_univ _,funext λ u=>by
   simp only[bF];split_ifs with hin
   . simp only[gB,bW];congr 1;exact et (by dsimp;omega)
   . exact hout u hin⟩)),zero_mul]
 rw[w,sum_image]
 . have j:∀ yb:e8 (n+a),M z (bF z c yb)=g.mat (gB z c) yb:=λ yb=>by
    rw[show M z _=_ from bK c e g z (bF z c yb),if_pos (λ u hu=>by simp[bF,hu]),bG]
   simp_rw[j];by_cases x : eZ z
   . simp only[pA,bI,x,ite_true]
     have k:∀ yb:e8 (n+a),∏ r:J 5,d r (gB (bF z c yb) r)=d c yb*∏ r ∈ Finset.univ.erase c,d r (gB z r):=λ yb=>(by rw[<- Finset.mul_prod_erase Finset.univ _ (mem_univ c),bG];exact e5 _ (prod_congr rfl λ r hr=>by rw[bH z (Finset.ne_of_mem_erase hr)]));simp_rw[k,<- mul_assoc,<- Finset.sum_mul];rw[<- Finset.mul_prod_erase Finset.univ _ (mem_univ c),Vs];exact e5 _ (prod_congr rfl λ r hr=>by rw[Vn (Finset.ne_of_mem_erase hr)])
   . simp[pA,bI,x]
 . intro F _ L _ h;simpa[bG] using e5 (gB · c) h
lemma bM(n a:ℕ)(y:E (e6 (n+a)))(c:Amp (n+a)):runQ (bD n a y 5 le_rfl) (pA (λ _=>c))=pA (λ _=>runQ y c):=by
 have z:∀(d:J 5) (j:d.val*(n+a)+(n+a)<=bk n a) (l:E (e6 (n+a))) (e:J 5->Amp (n+a)),runQ (l.map (bC (d.val*(n+a)) j)) (pA e)=pA (V e d (runQ l (e d))):=by
  intro d j l;induction l with
  | nil=>intro e;simp[runQ]
  | cons g l ih=>intro e;simp only[List.map_cons,runQ,foldl_cons];rw[bL];change runQ (l.map _) _=_;rw[ih];simp[runQ]
 have w:∀(k:ℕ) (x:k<=5),runQ (bD n a y k x) (pA (λ _=>c))=pA (λ r=>if r.val< k then runQ y c else c):=by
  intro k;induction k with
  | zero=>intro _;simp[bD,runQ]
  | succ k ih=>
   intro x;rw[bD,bn,ih (by omega),z ⟨k,x⟩];congr 1;funext r;by_cases C : r=⟨k,x⟩
   . subst C;simp
   . rw[Vn C];have:r.val≠k:=λ h=>C (et h);simp[show r.val< k+1<->r.val< k by omega]
 rw[w 5 le_rfl];congr 1;funext r;simp[r.isLt]
def bN{W:ℕ}:E (Nand W)->Equiv.Perm (e8 W)
 | []=>Equiv.refl _ | g::gs=>g.perm.trans (bN gs)
lemma bO{W:ℕ}(c:E (Nand W))(v:Amp W)(y:e8 W):runQ (c.map ew) v y=v ((bN c).symm y):=by
 induction c generalizing v y with
 | nil=>rfl
 | cons g c ih=>
  change runQ (c.map ew) ((ew g).mat.mulVec v) y=_;rw[ih];simp only[bN,Equiv.symm_trans_apply];let z:=(bN c).symm y;change ∑ x:e8 W,ket (g.perm x) z*v x=v (g.perm.symm z);rw[sum_eq_single (g.perm.symm z)]
  . simp[ket]
  . intro x _ d;simp[ket,show z≠g.perm x from λ h=>d (by rw[h,es])]
  . intro h;exact absurd (mem_univ _) h
lemma bP{W:ℕ}(c:E (Nand W))(z:e8 W)(d:∀ g ∈ c,z g.dst=0)(r:c.Pairwise (λ g h=>g.dst≠h.dst)):bN c z=runNand c z:=by
 induction c generalizing z with
 | nil=>rfl
 | cons g c ih=>obtain ⟨j,k⟩:=pairwise_cons.mp r;simp only[bN,Equiv.trans_apply,runNand,foldl_cons];have e:g.perm z=g.write z:=g.toggle_eq_write z (d g mem_cons_self);rw[e];exact ih _ (λ h hh=>by simp[Nand.write,(j h hh).symm,d h (mem_cons_of_mem _ hh)]) k
lemma bQ{n a:ℕ}(q:J (n+a))(e:Amp (n+a))(F:∑ y:e8 (n+a),ev (e y)=1)(c:E (Nand (bk n a)))(j:J (bk n a))(M:(J 5->J 2)->J 2)(h9:∀ g ∈ c,5*(n+a)<=g.dst.val)(ho:c.Pairwise (λ g h=>g.dst≠h.dst))(q0:∀ z,eZ z->runNand c z j=M (λ r=>z (bW r q))):probOne j (runQ (c.map ew) (pA (λ _=>e)))=∑ b:J 5->J 2,if M b=1 then ∏ r:J 5,(if b r=1 then probOne q e else 1 - probOne q e) else 0:=by
 classical
 have w:0< n+a:=Nat.pos_of_ne_zero (λ h=>by have:=q.isLt;omega);unfold probOne;simp_rw[bO];rw[<- Equiv.sum_comp (bN c)];simp only[es];let L:e8 (bk n a)->ℝ:=λ z=>if (bN c z) j=1 then ev (pA (λ _=>e) z) else 0;have R:∑ z:e8 (bk n a),L z=∑ z ∈ Finset.univ.image (bv n a w),L z:=by
  symm;apply sum_subset (subset_univ _);intro z _ hz;by_cases d : eZ z
  . exact absurd (mem_image.mpr ⟨λ r=>gB z r,mem_univ _,bz w d⟩) hz
  . simp[L,pA,d]
 change ∑ z:e8 (bk n a),L z=_;rw[R,sum_image]
 . let x (ys:J 5->e8 (n+a)):J 5->J 2:=λ r=>ys r q
   let S (ys:J 5->e8 (n+a)):ℝ:=∏ r:J 5,ev (e (ys r));have C:∀ ys,L (bv n a w ys)=if M (x ys)=1 then S ys else 0:=λ ys=>by
    have d:=bx n a w ys;have h5:∀ g ∈ c,bv n a w ys g.dst=0:=λ g hg=>by
     have hge:=h9 g hg;have W:g.dst.val - 5*(n+a)<30:=by have:=g.dst.isLt;unfold bk bj at this;omega
     have h6:eW (n:=n) (a:=a) ⟨g.dst.val - 5*(n+a),W⟩=g.dst:=et (by simp[eW];omega);have h1:=d ⟨g.dst.val - 5*(n+a),W⟩;rwa[h6] at h1
    dsimp[L];rw[bP c _ h5 ho,q0 _ d];have h0:(λ r=>bv n a w ys (bW r q))=x ys:=funext λ r=>congrFun (bw n a w ys r) q;rw[h0];simp only[pA,S,d,ite_true,bw,map_prod]
   simp_rw[C];have h3:∀ ys,(if M (x ys)=1 then S ys else 0)=∑ b:J 5->J 2,if M b=1 then (if x ys=b then S ys else 0) else 0:=λ ys=>by
    rw[sum_eq_single (x ys)]
    . simp
    . intro b _ hb;split_ifs with h1 h2
      . exact absurd h2.symm hb
      . rfl
      . rfl
    . intro h;exact absurd (mem_univ _) h
   simp_rw[h3];rw[sum_comm];apply sum_congr rfl;intro b _;by_cases h4 : M b=1
   . simp only[h4,ite_true]
     have h7:∀ ys,(if x ys=b then S ys else 0)=∏ r:J 5,(if ys r q=b r then ev (e (ys r)) else 0):=λ ys=>by
      by_cases k : x ys=b
      . rw[if_pos k];exact prod_congr rfl λ r _=>by rw[if_pos (congrFun k r)]
      . rw[if_neg k];have h8:∃ r,ys r q≠b r:=by by_contra ha;push_neg at ha;exact k (funext ha)
        rcases h8 with ⟨r,hr⟩;symm;exact Finset.prod_eq_zero (mem_univ r) (by simp[hr])
     simp_rw[h7];rw[(Fintype.prod_sum (λ (r:J 5) (y:e8 (n+a))=>if y q=b r then ev (e y) else 0)).symm];apply prod_congr rfl;intro r _;generalize hbr:b r=v;fin_cases v
     . simp only[Fin.isValue,Fin.zero_eta,zero_ne_one,ite_false]
       have hs:(∑ y:e8 (n+a),if y q=0 then ev (e y) else 0)+ (∑ y:e8 (n+a),if y q=1 then ev (e y) else 0)=∑ y:e8 (n+a),ev (e y):=by
        rw[<- sum_add_distrib];exact sum_congr rfl λ y _=>by generalize y q=bit;fin_cases bit<;>simp
       rw[F] at hs;linarith
     . simp only[Fin.isValue,Fin.mk_one,ite_true]
   . simp[h4]
 . intro ys1 _ ys2 _ h;funext r;simpa[bw] using e5 (gB · r) h
inductive bR where | blk (r:J 5) | ext (j:J 30) deriving DecidableEq
abbrev bS:=bR × bR × J 30
def bT:E bS:=[(.blk 0,.blk 0,0),(.blk 1,.blk 1,1),(.ext 0,.ext 1,2),(.blk 0,.blk 1,3),(.ext 3,.ext 3,4),(.blk 2,.blk 2,5),(.blk 3,.blk 3,6),(.ext 5,.ext 6,7),(.blk 2,.blk 3,8),(.ext 8,.ext 8,9),(.ext 4,.ext 7,10),(.ext 10,.ext 10,11),(.ext 2,.ext 9,12),(.ext 12,.ext 12,13),(.ext 11,.ext 11,14),(.ext 13,.ext 13,15),(.ext 14,.ext 15,16),(.ext 2,.ext 7,17),(.ext 17,.ext 17,18),(.ext 4,.ext 4,19),(.ext 9,.ext 9,20),(.ext 19,.ext 20,21),(.ext 21,.ext 21,22),(.ext 18,.ext 18,23),(.ext 22,.ext 23,24),(.blk 4,.ext 24,25),(.ext 25,.ext 25,26),(.ext 16,.ext 16,27),(.ext 26,.ext 26,28),(.ext 27,.ext 28,29)]
def bR.lt:bR->J 30->ee | .blk _,_=>Y | .ext j,d=>decide (j.val< d.val)
def bS.ok(g:bS):ee:=g.1.lt g.2.2 && g.2.1.lt g.2.2
lemma bU:∀ g ∈ bT,g.ok=Y:=by decide
lemma bV:(bT.map (λ g=>g.2.2)).Nodup:=by decide
def bR.toF(n a:ℕ)(q:J (n+a)):bR->J (bk n a) | .blk r=>bW r q | .ext j=>eW j
lemma bR.ne_ext(n a:ℕ)(q:J (n+a))(c:bR)(d:J 30)(h:c.lt d=Y):c.toF n a q≠eW d:=by
 intro g;have e:=e5 Fin.val g;cases c with
 | blk r=>simp only[bR.toF,bW,eW] at e;have:(r.val+1)*(n+a)<=5*(n+a):=ej _ r.isLt;rw[eg,eh] at this;have:=q.isLt;omega
 | ext j=>simp only[bR.toF,eW] at e;simp only[bR.lt,decide_eq_true_eq] at h;omega
def bS.toN(n a:ℕ)(q:J (n+a))(g:bS)(c:g.ok=Y):Nand (bk n a):=⟨g.1.toF n a q,g.2.1.toF n a q,eW g.2.2,bR.ne_ext _ _ _ _ _ (Bool.and_elim_left c),bR.ne_ext _ _ _ _ _ (Bool.and_elim_right c)⟩
def bX(n a:ℕ)(q:J (n+a)):(gs:E bS)->(∀ g ∈ gs,g.ok=Y)->E (Nand (bk n a))
 | [],_=>[]
 | g::gs,h=>g.toN n a q (h g (mem_cons_self ..))::bX n a q gs (λ g' hg'=>h g' (mem_cons_of_mem _ hg'))
def bZ(n a:ℕ)(q:J (n+a)):E (Nand (bk n a)):=bX n a q bT bU
lemma c4(n a:ℕ)(q:J (n+a))(c:E bS)(h):(bX n a q c h).length=c.length:=by
 induction c with | nil=>rfl | cons _ _ ih=>simp[bX,ih]
lemma c5(n a:ℕ)(q:J (n+a))(d:E bS)(h):∀ g ∈ bX n a q d h,5*(n+a)<=g.dst.val:=by
 induction d with
 | nil=>intro _ e;cases e
 | cons g d ih=>
  intro j c;rcases mem_cons.mp c with rfl | c
  . simp[bS.toN,eW]
  . exact ih _ _ c
lemma c6(n a:ℕ)(q:J (n+a))(c:E bS)(h):(bX n a q c h).map Nand.dst=c.map (λ g=>eW g.2.2):=by
 induction c with | nil=>rfl | cons _ _ ih=>simp[bX,bS.toN,ih]
lemma c7(n a:ℕ)(q:J (n+a)):(bZ n a q).Pairwise (λ g h=>g.dst≠h.dst):=by
 have c:((bZ n a q).map Nand.dst).Nodup:=by rw[bZ,c6,show bT.map (λ g=>eW (n:=n) (a:=a) g.2.2)=(bT.map (λ g=>g.2.2)).map eW by simp[List.map_map]];exact bV.map (λ i j hij=>et (by have:=e5 Fin.val hij;simp[eW] at this;omega))
 exact List.pairwise_map.mp c
def c8(b:J 5->J 2)(e:E (J 2)):bR->J 2 | .blk r=>b r | .ext j=>e.getD j.val 0
def c9(b:J 5->J 2):E bS->E (J 2)->E (J 2)
 | [],e=>e | (wa,wb,d)::gs,e=>c9 b gs (e.set d.val (1 - c8 b e wa*c8 b e wb))
lemma ca{e:Type*}(l:E e)(i j:ℕ)(v d:e)(g:i< l.length):(l.set i v).getD j d=if j=i then v else l.getD j d:=by
 by_cases c : j< l.length
 . rw[List.getD_eq_getElem _ _ (by simp[c]),List.getD_eq_getElem _ _ c,List.getElem_set]
   by_cases h : i=j
   . subst h;simp
   . simp[h,Ne.symm h]
 . rw[if_neg (by omega),List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (Nat.le_of_not_lt c)]
lemma cc(n a:ℕ)(q:J (n+a))(W:E bS)(h)(z:e8 (bk n a))(e:E (J 2))(w:e.length=30)(he:∀ j:J 30,z (eW j)=e.getD j.val 0):∀ j:J 30,runNand (bX n a q W h) z (eW j)=(c9 (λ r=>z (bW r q)) W e).getD j.val 0:=by
 induction W generalizing z e with
 | nil=>exact he
 | cons g W ih=>
  rcases g with ⟨R,S,d⟩;intro j;simp only[bX,runNand,foldl_cons,c9]
  have h0:∀ mw:bR,z (mw.toF n a q)=c8 (λ r=>z (bW r q)) e mw:=λ mw=>by cases mw with | blk _=>rfl | ext k=>exact he k
  let x:=1 - c8 (λ r=>z (bW r q)) e R*c8 (λ r=>z (bW r q)) e S;have C:(bS.toN n a q (R,S,d) (h _ (mem_cons_self ..))).value z=x:=(by simp[Nand.value,bS.toN,h0,x]);let y:=(bS.toN n a q (R,S,d) (h _ (mem_cons_self ..))).write z;have F:(λ r=>y (bW r q))=(λ r=>z (bW r q)):=funext λ r=>by have c:bW (n:=n) (a:=a) r q≠eW d:=bR.ne_ext n a q (.blk r) d rfl;simp[y,Nand.write,bS.toN,Vn c]
  have h1:∀ k:J 30,y (eW k)=(e.set d.val x).getD k.val 0:=λ k=>by
   rw[ca e d.val k.val x 0 (by omega)];by_cases hk : k=d
   . subst hk;have L:(bS.toN n a q (R,S,k) (h _ (mem_cons_self ..))).dst=eW k:=rfl
     rw[<- L];simp only[y,Nand.write,Vs,ite_true];exact C
   . have M:k.val≠d.val:=λ hv=>hk (et hv)
     have c:eW (n:=n) (a:=a) k≠eW d:=λ h'=>M (by have:=e5 Fin.val h';simp[eW] at this;omega);simp[y,Nand.write,bS.toN,Vn c,M,he k]
  simpa[runNand,F,x] using ih (λ g' hg'=>h g' (mem_cons_of_mem _ hg')) y (e.set d.val x) (by simp[w]) h1 j
def cd(b:J 5->J 2):J 2:=if 3<=(b 0).val+(b 1).val+(b 2).val+(b 3).val+(b 4).val then 1 else 0
lemma ce:∀ b0 b1 b2 b3 b4:J 2,(c9 ![b0,b1,b2,b3,b4] bT (List.replicate 30 0)).getD 29 0=if 3<=b0.val+b1.val+b2.val+b3.val+b4.val then 1 else 0:=by decide
lemma cf(b:J 5->J 2):(c9 b bT (List.replicate 30 0)).getD 29 0=cd b:=by
 have c:b=![b 0,b 1,b 2,b 3,b 4]:=by funext i;fin_cases i<;>rfl
 conv_lhs=>rw[c]
 exact ce (b 0) (b 1) (b 2) (b 3) (b 4)
def cg:(J 2 × J 2 × J 2 × J 2 × J 2) ≃ (J 5->J 2):=⟨λ ⟨b0,b1,b2,b3,b4⟩=>![b0,b1,b2,b3,b4],λ b=>(b 0,b 1,b 2,b 3,b 4),
  λ ⟨_,_,_,_,_⟩=>rfl,λ b=>by funext i;fin_cases i<;>rfl⟩
lemma ch(p:ℝ):(∑ b:J 5->J 2,if cd b=1 then ∏ r:J 5,(if b r=1 then p else 1 - p) else 0)=6*p^5 - 15*p^4+10*p^3:=by rw[<- Equiv.sum_comp cg];simp only[Fintype.sum_prod_type,Fin.sum_univ_two,Fin.prod_univ_five,cg,Equiv.coe_fn_mk,cd,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val];norm_num;ring
lemma ci{p:ℝ}(w:2 / 3<=p)(j:p<=1):(3 / 4:ℝ)<=6*p^5 - 15*p^4+10*p^3:=by set t:=p - 2 / 3 with ht;have c:0<=t:=(by linarith [ht]);have d:t<=1 / 3:=(by linarith [ht]);have e:t^2<=1 / 9:=(by nlinarith);have k:=pow_nonneg c 3;have r:=pow_nonneg c 4;have g:0<=40 / 27 - 20 / 9*t - 10 / 3*t^2+5*t^3+6*t^4:=(by linarith);have h:6*p^5 - 15*p^4+10*p^3 - 64 / 81=t*(40 / 27 - 20 / 9*t - 10 / 3*t^2+5*t^3+6*t^4):=(by dsimp[t];ring);linarith [mul_nonneg c g]
lemma cj{p:ℝ}(c:0<=p)(e:p<=1 / 3):6*p^5 - 15*p^4+10*p^3<=1 / 4:=by have d:6*(1 - p)^5 - 15*(1 - p)^4+10*(1 - p)^3=1 - (6*p^5 - 15*p^4+10*p^3):=(by ring);linarith [ci (p:=1 - p) (by linarith) (by linarith)]
def ck{n:ℕ}(C:e9 e6 n):e9 e6 n where
 ancillas:=bj n C.ancillas
 output:=eW 29
 gates:=br n C.ancillas 4 le_rfl++bD n C.ancillas C.gates 5 le_rfl++(bZ n C.ancillas C.output).map ew
lemma cl{F:∀ n,e9 e6 n}(r:PolySize F):PolySize (λ n=>ck (F n)):=by
 rcases r with ⟨c,d,k⟩;refine ⟨5*c+70,d+1,λ n=>?_⟩
 have w:=k n;have e:(ck (F n)).gates.length=4*n+5*(F n).gates.length+30:=(by simp only[ck,dV,length_map,bt,bE,bZ,c4];rfl);have g:=Nat.one_le_pow d (n+1) (el n);have h:=em (el n) (Nat.le_succ d);have j:n+1<=(n+1)^(d+1):=(by simpa[pow_one] using em (el n) (show 1<=d+1 by omega));dsimp[ck,bj] at*;rw[e];nlinarith
lemma cm(F:∀ n,e9 e6 n)(x:e7):acceptance (λ n=>ck (F n)) x=6*(acceptance F x)^5 - 15*(acceptance F x)^4+10*(acceptance F x)^3:=by
 let C:=F x.length;have e:0< x.length+C.ancillas:=Nat.pos_of_ne_zero (λ h=>by have:=C.output.isLt;omega);unfold acceptance;dsimp[ck];rw[bn,bn,bA e,bM];let d:=runQ C.gates (ket (initial x C.ancillas));have c:∑ y:e8 (x.length+C.ancillas),ev (d y)=1:=by
  rw[runQ_mass];classical simp[ket,apply_ite ev]
 rw[bQ C.output d c (bZ x.length C.ancillas C.output) (eW 29) cd (c5 x.length C.ancillas C.output bT bU) (c7 x.length C.ancillas C.output)
  (λ z hz=>by
   rw[bZ,cc _ _ _ _ _ z (List.replicate 30 0) (by simp)
    (λ j=>by rw[hz j,List.getD_eq_getElem _ _ (by simp[j.isLt]),List.getElem_replicate]) 29];exact cf _)]
 exact ch (probOne C.output d)
end UQ
section DSL
open Turing Function List
section BoolStackDSL
structure cn (k:ℕ) where
 Q:Type
 [finQ:Fintype Q]
 [decQ:ec Q]
 start:Q
 done:Q
 prog:Q->an k Q
 hdone:prog done=.halt
instance {k:ℕ} (P:cn k):Fintype P.Q:=P.finQ
instance {k:ℕ} (P:cn k):ec P.Q:=P.decQ
def cn.v{k:ℕ}(P:cn k)(c d:ao k)(t:ℕ):Prop:=ar P.prog (P.start,c) (P.done,d) t
lemma cn.v.m{k:ℕ}{P:cn k}{S₁ S₂ t₁ t2}(h:P.v S₁ S₂ t₁)(c:t₁<=t2:=by omega):P.v S₁ S₂ t2:=ar.m h c
def co{k:ℕ}{Q1 Q2:Type}(f:Q1->Q2)(onHalt:an k Q2):an k Q1->an k Q2
 | .goto q=>.goto (f q) | .push i b q=>.push i b (f q)
 | .pop i e fa tr=>.pop i (f e) (f fa) (f tr) | .halt=>onHalt
lemma cp{k:ℕ}{Q1 Q2:Type}(d:Q1->an k Q1)(L:Q2->an k Q2)(f:Q1->Q2)(j:an k Q2)(z:∀ q,L (f q)=co f j (d q)){y R:Q1}{c x:ao k}{t:ℕ}(h:ar d (y,c) (R,x) t):ar L (f y,c) (f R,x) t:=by
 rcases h with ⟨m,M,w⟩;refine ⟨m,M,?_⟩;clear M
 induction m generalizing y c with
 | zero=>simp only[dZ,eo] at w ⊢;rcases w with ⟨rfl,rfl⟩;rfl
 | succ m ih=>
  rw[dY] at w ⊢;cases e : aq d (y,c) with
  | none=>simp only[ep,e] at w;rw[a0] at w;cases w
  | some mid=>
   rcases mid with ⟨S,W⟩;simp only[ep,e] at w
   have F:aq L (f y,c)=D (f S,W):=by
    simp only[aq,z] at e ⊢;cases C : d y with
    | halt=>simp[C] at e
    | goto _=>simp[C] at e;rcases e with ⟨rfl,rfl⟩;rfl
    | push _ _ _=>simp[C] at e;rcases e with ⟨rfl,rfl⟩;rfl
    | pop i _ _ _=>
     simp[C] at e;cases g : c i with
     | nil=>simp[g] at e;rcases e with ⟨rfl,rfl⟩;simp[co,g]
     | cons b r=>cases b<;>simp[g] at e<;>rcases e with ⟨rfl,rfl⟩<;>simp[co,g]
   simp only[ep,F];exact ih w
def cq(k:ℕ):cn k:=⟨Unit,(),(),λ _=>.halt,rfl⟩
lemma cr{k:ℕ}(S:ao k):(cq k).v S S 0:=ar.refl _ _
def cs{k:ℕ}(i:J (k+1))(b:ee):cn k:=⟨ee,dO,Y,λ | false=>.push i b Y | true=>.halt,rfl⟩
lemma ct{k:ℕ}(i:J (k+1))(b:ee)(S:ao k):(cs i b).v S (V S i (b::S i)) 1:=ar.s rfl
def I{k:ℕ}(c d:cn k):cn k where
 Q:=c.Q ⊕ d.Q;start:=.inl c.start;done:=.inr d.done
 prog
   | .inl q=>co .inl (.goto (.inr d.start)) (c.prog q)
   | .inr q=>co .inr .halt (d.prog q)
 hdone:=by simp[d.hdone,co]
lemma K{k:ℕ}{c d:cn k}{S₁ S₂ S₃ t₁ t2}(e:c.v S₁ S₂ t₁)(g:d.v S₂ S₃ t2):(I c d).v S₁ S₃ (t₁+t2+1):=by have h:=cp c.prog (I c d).prog .inl (.goto (.inr d.start)) (λ _=>rfl) e;have j:ar (I c d).prog (.inl c.done,S₂) (.inr d.start,S₂) 1:=ar.s (by simp[I,c.hdone,co]);have r:=cp d.prog (I c d).prog .inr .halt (λ _=>rfl) g;exact (h.t (j.t r)).m
def cu{k:ℕ}(i:J (k+1))(c d e:cn k):cn k where
 Q:=ed (Unit ⊕ c.Q ⊕ d.Q ⊕ e.Q);start:=D (.inl ());done:=N
 prog
  | none=>.halt
  | some (.inl ())=>.pop i (D (.inr (.inl c.start))) (D (.inr (.inr (.inl d.start)))) (D (.inr (.inr (.inr e.start))))
  | some (.inr (.inl q))=>co (λ x=>D (.inr (.inl x))) (.goto N) (c.prog q)
  | some (.inr (.inr (.inl q)))=>co (λ x=>D (.inr (.inr (.inl x)))) (.goto N) (d.prog q)
  | some (.inr (.inr (.inr q)))=>co (λ x=>D (.inr (.inr (.inr x)))) (.goto N) (e.prog q)
 hdone:=rfl
lemma cv{k:ℕ}{i:J (k+1)}{c e g:cn k}{S₁ S₂ t}(w:c.v S₁ S₂ t)(d:S₁ i=[]:=by simp+zetaDelta [*]):(cu i c e g).v S₁ S₂ (t+2):=by let P:=(cu i c e g).prog;have h:=ar.s (P:=P) (c₁:=(D (.inl ()),S₁)) (c₂:=(D (.inr (.inl c.start)),S₁)) (by simp[P,cu,d]);have j:=cp c.prog P (λ x=>D (.inr (.inl x))) (.goto N) (λ _=>rfl) w;have r:=ar.s (P:=P) (c₁:=(D (.inr (.inl c.done)),S₂)) (c₂:=(N,S₂)) (by simp[P,cu,c.hdone,co]);exact (h.t (j.t r)).m
lemma cw{k:ℕ}{i:J (k+1)}{e g c:cn k}{S₁ S₂ rest t}(w:c.v (V S₁ i rest) S₂ t)(d:S₁ i=Y::rest:=by simp+zetaDelta [*]):(cu i e g c).v S₁ S₂ (t+2):=by let P:=(cu i e g c).prog;have h:=ar.s (P:=P) (c₁:=(D (.inl ()),S₁)) (c₂:=(D (.inr (.inr (.inr c.start))),V S₁ i rest)) (by simp[P,cu,d]);have j:=cp c.prog P (λ x=>D (.inr (.inr (.inr x)))) (.goto N) (λ _=>rfl) w;have r:=ar.s (P:=P) (c₁:=(D (.inr (.inr (.inr c.done))),S₂)) (c₂:=(N,S₂)) (by simp[P,cu,c.hdone,co]);exact (h.t (j.t r)).m
def cx{k:ℕ}(i:J (k+1))(c d:cn k):cn k where
 Q:=ed (Unit ⊕ c.Q ⊕ d.Q);start:=D (.inl ());done:=N
 prog
  | none=>.halt
  | some (.inl ())=>.pop i N (D (.inr (.inl c.start))) (D (.inr (.inr d.start)))
  | some (.inr (.inl q))=>co (λ x=>D (.inr (.inl x))) (.goto (D (.inl ()))) (c.prog q)
  | some (.inr (.inr q))=>co (λ x=>D (.inr (.inr x))) (.goto (D (.inl ()))) (d.prog q)
 hdone:=rfl
lemma cy{k:ℕ}{i:J (k+1)}{d e:cn k}{S}(c:S i=[]):(cx i d e).v S S 1:=ar.s (by simp[cx,c])
lemma cz{k:ℕ}{i:J (k+1)}{c d:cn k}{S₁ S₂ S₃ rest t₁ t2}(e:S₁ i=dO::rest)(r:c.v (V S₁ i rest) S₂ t₁)(w:(cx i c d).v S₂ S₃ t2):(cx i c d).v S₁ S₃ (t₁+t2+2):=by let P:=(cx i c d).prog;have g:=ar.s (P:=P) (c₁:=(D (.inl ()),S₁)) (c₂:=(D (.inr (.inl c.start)),V S₁ i rest)) (by simp[P,cx,e]);have h:=cp c.prog P (λ x=>D (.inr (.inl x))) (.goto (D (.inl ()))) (λ _=>rfl) r;have j:=ar.s (P:=P) (c₁:=(D (.inr (.inl c.done)),S₂)) (c₂:=(D (.inl ()),S₂)) (by simp[P,cx,c.hdone,co]);exact (g.t (h.t (j.t w))).m
lemma cA{k:ℕ}{i:J (k+1)}{d c:cn k}{S₁ S₂ S₃ rest t₁ t2}(e:S₁ i=Y::rest)(r:c.v (V S₁ i rest) S₂ t₁)(w:(cx i d c).v S₂ S₃ t2):(cx i d c).v S₁ S₃ (t₁+t2+2):=by let P:=(cx i d c).prog;have g:=ar.s (P:=P) (c₁:=(D (.inl ()),S₁)) (c₂:=(D (.inr (.inr c.start)),V S₁ i rest)) (by simp[P,cx,e]);have h:=cp c.prog P (λ x=>D (.inr (.inr x))) (.goto (D (.inl ()))) (λ _=>rfl) r;have j:=ar.s (P:=P) (c₁:=(D (.inr (.inr c.done)),S₂)) (c₂:=(D (.inl ()),S₂)) (by simp[P,cx,c.hdone,co]);exact (g.t (h.t (j.t w))).m
def cB{k:ℕ}(i:J (k+1))(c:cn k):cn k where
 Q:=ed (ed c.Q);start:=D N;done:=N
 prog
   | none=>.halt | some none=>.pop i N N (D (D c.start))
   | some (some q)=>co (λ x=>D (D x)) (.goto (D N)) (c.prog q)
 hdone:=rfl
lemma cC{k:ℕ}{i:J (k+1)}{d:cn k}{S rest}(c:S i=dO::rest):(cB i d).v S (V S i rest) 1:=ar.s (by simp[cB,c])
lemma cD{k:ℕ}{i:J (k+1)}{c:cn k}{S₁ S₂ S₃ rest t₁ t2}(d:S₁ i=Y::rest)(j:c.v (V S₁ i rest) S₂ t₁)(r:(cB i c).v S₂ S₃ t2):(cB i c).v S₁ S₃ (t₁+t2+2):=by let P:=(cB i c).prog;have e:=ar.s (P:=P) (c₁:=(D N,S₁)) (c₂:=(D (D c.start),V S₁ i rest)) (by simp[P,cB,d]);have g:=cp c.prog P (λ x=>D (D x)) (.goto (D N)) (λ _=>rfl) j;have h:=ar.s (P:=P) (c₁:=(D (D c.done),S₂)) (c₂:=(D N,S₂)) (by simp[P,cB,c.hdone,co]);exact (e.t (g.t (h.t r))).m
def cE{k:ℕ}(i:J (k+1)):cn k:=cx i (cq k) (cq k)
lemma cF{k:ℕ}(i:J (k+1))(S:ao k):(cE i).v S (V S i []) (2*(S i).length+1):=by
 generalize hl:S i=l;induction l generalizing S with
 | nil=>rw[show V S i []=S by rw[<- hl];exact Ve i S];exact cy hl
 | cons b r ih=>
  have c:=ih (V S i r) (Vs ..);rw[Vi] at c;cases b
  . exact (cz hl (cr _) c).m (by simp;omega)
  . exact (cA hl (cr _) c).m (by simp;omega)
def cG{k:ℕ}(c dst:J (k+1)):cn k:=cx c (cs dst dO) (cs dst Y)
lemma cH{k:ℕ}(c dst:J (k+1))(S:ao k)(e:c≠dst:=by decide):(cG c dst).v S (V (V S c []) dst (O (S c)++S dst)) (3*(S c).length+1):=by
 generalize hl:S c=l;induction l generalizing S with
 | nil=>
  have x:V (V S c []) dst (O ([]:e7)++S dst)=S:=by
   funext j;by_cases g : j=dst;· subst j;simp[Vn e.symm]
   . by_cases w : j=c;· subst j;simp[g,hl]
     . simp[g,w]
  rw[x];exact cy hl
 | cons b r ih=>
  let S1:=V S c r;let S2:=V S1 dst (b::S1 dst);have d:=ih S2 (by simp[S2,S1,Vn e]);have h:V (V S2 c []) dst (O r++S2 dst)=V (V S c []) dst (O (b::r)++S dst):=by
   funext j;by_cases g : j=dst;· subst j;simp[S2,S1,Vn e.symm]
   . by_cases w : j=c;· subst j;simp[g]
     . simp[S2,S1,g,w]
  rw[h] at d;cases b
  . exact (cz hl (ct dst dO S1) d).m (by simp;omega)
  . exact (cA hl (ct dst Y S1) d).m (by simp;omega)
def cI{k:ℕ}(c dst d:J (k+1)):cn k:=I (cx c (cq k) (I (cs dst Y) (cs d Y))) (cG d c)
lemma cJ{k:ℕ}(d dst c:J (k+1))(S:ao k)(x:ℕ)(F:S d=Z x Y:=by simp+zetaDelta [*])(ht:S c=[]:=by simp+zetaDelta [*])(hsd:d≠dst:=by decide)(hst:d≠c:=by decide)(hdt:dst≠c:=by decide):(cI d dst c).v S (V S dst (Z x Y++S dst)) (8*x+3):=by
 let g (S0:ao k) (m:ℕ):=V (V (V S0 d []) dst (Z m Y++S0 dst)) c (Z m Y++S0 c);have L:∀(m:ℕ) (S0:ao k),S0 d=Z m Y->(cx d (cq k) (I (cs dst Y) (cs c Y))).v S0 (g S0 m) (5*m+1):=by
  intro m;induction m with
  | zero=>
   intro S0 C;have w:g S0 0=S0:=by
    funext j;by_cases e : j=c;· subst j;simp[g,Vn hdt.symm,Vn hst.symm]
    . by_cases h : j=dst;· subst j;simp[g,e,Vn hsd.symm]
      . by_cases r : j=d;· subst j;simp[g,e,h,C]
        . simp[g,e,h,r]
   rw[w];exact cy C
  | succ m ih=>
   intro S0 C;let S1:=V S0 d (Z m Y);let S2:=V S1 dst (Y::S1 dst);let S3:=V S2 c (Y::S2 c);have y:=ih S3 (by simp[S3,S2,S1,Vn hst,Vn hsd]);have w:g S3 m=g S0 (m+1):=by
    funext j;by_cases e : j=c;· subst j;simp[g,S3,S2,S1,Vn hdt.symm,Vn hst.symm,replicate_succ']
    . by_cases h : j=dst;· subst j;simp[g,S3,S2,S1,e,Vn hsd.symm,replicate_succ']
      . by_cases r : j=d;· subst j;simp[g,e,h]
        . simp[g,S3,S2,S1,e,h,r]
   rw[w] at y;exact (cA (by simpa[Zs] using C) (K (ct dst Y S1) (ct c Y S2)) y).m
 have W:=L x S F;let z:=g S x;have R:=cH c d z hst.symm;have w:V (V z c []) d (O (z c)++z d)=V S dst (Z x Y++S dst):=by
  funext j;by_cases r : j=d;· subst j;simp[z,g,hsd,Vn hst,Vn hdt,ht,F]
  . by_cases e : j=c;· subst j;simp[r,hdt.symm,ht]
    . by_cases h : j=dst;· subst j;simp[z,g,r,e]
      . simp[z,g,r,e,h]
 rw[w] at R;have M:(z c).length=x:=(by simp[z,g,ht]);exact (K W R).m (by rw[M];omega)
def cK{k:ℕ}(src dst tmp:J (k+1)):ℕ->cn k
 | 0=>cq k | c+1=>I (cI src dst tmp) (cK src dst tmp c)
lemma cL{k:ℕ}(d dst e:J (k+1))(c x:ℕ)(S:ao k)(g:S d=Z x Y:=by simp+zetaDelta [*])(ht:S e=[]:=by simp+zetaDelta [*])(hsd:d≠dst:=by decide)(hst:d≠e:=by decide)(hdt:dst≠e:=by decide):(cK d dst e c).v S (V S dst (Z (c*x) Y++S dst)) (c*(8*x+4)):=by
 induction c generalizing S with
 | zero=>rw[show V S dst (Z (0*x) Y++S dst)=S by simp[Ve]];simpa[cK] using cr S
 | succ c ih=>
  have w:=cJ d dst e S x g ht hsd hst hdt;let S1:=V S dst (Z x Y++S dst);have r:=ih S1 (by simp[S1,Vn hsd,g]) (by simp[S1,Vn hdt.symm,ht]);have h:V S1 dst (Z (c*x) Y++S1 dst)=V S dst (Z ((c+1)*x) Y++S dst):=by
   funext j;by_cases y : j=dst;· subst j;simp only[S1,Vs];rw[<- append_assoc,<- Za,Nat.succ_mul]
   . simp[S1,y]
  rw[h] at r;exact (K w r).m (by nlinarith)
def cM{k:ℕ}(i:J (k+1)):e7->cn k
 | []=>cq k | b::bs=>I (cs i b) (cM i bs)
lemma cN{k:ℕ}(i:J (k+1))(w:e7)(S:ao k):(cM i w).v S (V S i (O w++S i)) (2*w.length):=by
 induction w generalizing S with
 | nil=>rw[show V S i (O ([]:e7)++S i)=S by simp[Ve]];exact cr S
 | cons b bs ih=>
  have e:=ct i b S;have d:=ih (V S i (b::S i));have c:V (V S i (b::S i)) i (O bs++V S i (b::S i) i)=V S i (O (b::bs)++S i):=(by simp);rw[c] at d;exact (K e d).m (by simp;omega)
def cO{k:ℕ}(d c e:J (k+1)):cn k:=I (cI d c e) (cs c dO)
lemma cQ{k:ℕ}(d c e:J (k+1))(S:ao k)(x:ℕ)(g:S d=Z x Y:=by simp+zetaDelta [*])(ht:S e=[]:=by simp+zetaDelta [*])(hso:d≠c:=by decide)(hst:d≠e:=by decide)(hot:c≠e:=by decide):(cO d c e).v S (V S c (O (U x)++S c)) (8*x+5):=by have r:=cJ d c e S x g ht hso hst hot;have j:=ct c dO (V S c (Z x Y++S c));have h:V (V S c (Z x Y++S c)) c (dO::V S c (Z x Y++S c) c)=V S c (O (U x)++S c):=(by simp[field]);rw[h] at j;exact (K r j).m
def cR{k:ℕ}(code dst c:J (k+1)):cn k:=I (cB code (I (cs dst Y) (cs c Y))) (cs c dO)
lemma cS{k:ℕ}(code dst c:J (k+1))(S:ao k)(x:ℕ)(d:e7)(hc:S code=U x++d:=by simp+zetaDelta [*])(hcd:code≠dst:=by decide)(hcb:code≠c:=by decide)(hdb:dst≠c:=by decide):(cR code dst c).v S (V (V (V S code d) dst (Z x Y++S dst)) c (O (U x)++S c)) (5*x+3):=by
 let e (S0:ao k) (m:ℕ):=V (V (V S0 code d) dst (Z m Y++S0 dst)) c (Z m Y++S0 c);have r:∀(m:ℕ) (S0:ao k),S0 code=U m++d->(cB code (I (cs dst Y) (cs c Y))).v S0 (e S0 m) (5*m+1):=by
  intro m;induction m with
  | zero=>
   intro S0 h0;have F:S0 code=dO::d:=(by simpa[field] using h0);have g:e S0 0=V S0 code d:=by
    funext j;by_cases y : j=c;· subst j;simp[e,Vn hdb.symm,Vn hcb.symm]
    . by_cases C : j=dst;· subst j;simp[e,y,Vn hcd.symm]
      . simp[e,y,C]
   rw[g];exact cC F
  | succ m ih=>
   intro S0 hm;have R:S0 code=Y::(U m++d):=(by simpa[field,Zs] using hm);let S1:=V S0 code (U m++d);let S2:=V S1 dst (Y::S1 dst);let S3:=V S2 c (Y::S2 c);have w:=K (ct dst Y S1) (ct c Y S2);have h:=ih S3 (by simp[S3,S2,S1,Vn hcb,Vn hcd]);have g:e S3 m=e S0 (m+1):=by
    funext j;by_cases y : j=c;· subst j;simp[e,S3,S2,S1,Vn hdb.symm,Vn hcb.symm,replicate_succ']
    . by_cases C : j=dst;· subst j;simp[e,S3,S2,S1,y,Vn hcd.symm,replicate_succ']
      . by_cases L : j=code;· subst j;simp[e,y,C]
        . simp[e,S3,S2,S1,y,C,L]
   rw[g] at h;exact (cD R w h).m
 have W:=r x S hc;let z:=e S x;have M:=ct c dO z;have g:V z c (dO::z c)=V (V (V S code d) dst (Z x Y++S dst)) c (O (U x)++S c):=(by simp[z,e,field]);rw[g] at M;exact (K W M).m
abbrev cT:=J (12+1)
abbrev B:cT:=11
abbrev o:cT:=12
@[simp] lemma cV:B.val=11:=rfl
@[simp] lemma cW:o.val=12:=rfl
@[simp] lemma cX:B≠0:=by decide
@[simp] lemma cY:o≠0:=by decide
@[simp] lemma cZ(S:ao 12)(i j:cT)(v:e7):V S i v j=if j.val=i.val then v else S j:=by simp[update_apply,Fin.ext_iff]
@[simp] lemma d0(n:ℕ)(j:cT):au 12 n j=if j.val=0 then Z n Y else []:=by
 unfold au;by_cases h : j=0
 . subst h;rfl
 . have c:j.val≠0:=λ e=>h (et e);simp[h,c]
def d1:A->e7 | none=>[dO,dO] | some false=>[Y,dO] | some true=>[Y,Y]
def d2:e7->ListBlank A
 | false::false::r=>(d2 r).cons N | true::false::r=>(d2 r).cons (D dO)
 | true::true::r=>(d2 r).cons (D Y) | _=>ef []
@[simp] lemma d3(a:A)(r:e7):d2 (d1 a++r)=(d2 r).cons a:=by
 cases a with | none=>rfl | some b=>cases b<;>rfl
def d4(l:e7):Prop:=∃ xs:E A,l=xs.flatMap d1
def d5:ee->cT | false=>9 | true=>8
inductive d6 (s:ℕ) where
 | pop1 (q:J (s+1)) (d:ee) | pop2F (q:J (s+1)) (d:ee) | pop2T (q:J (s+1)) (d:ee)
 | step (q:J (s+1)) (hd:A) | push1 (q:J (s+1)) (d:ee) (b:ee)
 | ext1 | ext2 | extP (b:ee) | done
deriving DecidableEq
abbrev d7(s:ℕ):=(J (s+1) × ee × J 3) ⊕ (J (s+1) × A) ⊕ (J (s+1) × ee × ee) ⊕ J 5
def d8{s:ℕ}:d6 s->d7 s
 | .pop1 q d=>.inl (q,d,0) | .pop2F q d=>.inl (q,d,1) | .pop2T q d=>.inl (q,d,2)
 | .step q h=>.inr (.inl (q,h)) | .push1 q d b=>.inr (.inr (.inl (q,d,b)))
 | .ext1=>.inr (.inr (.inr 0)) | .ext2=>.inr (.inr (.inr 1)) | .extP false=>.inr (.inr (.inr 2))
 | .extP true=>.inr (.inr (.inr 3)) | .done=>.inr (.inr (.inr 4))
def d9{s:ℕ}:d7 s->d6 s
 | .inl (q,d,i)=>match i.val with | 0=>.pop1 q d | 1=>.pop2F q d | _=>.pop2T q d
 | .inr (.inl (q,h))=>.step q h | .inr (.inr (.inl (q,d,b)))=>.push1 q d b
 | .inr (.inr (.inr i))=>match i.val with | 0=>.ext1 | 1=>.ext2 | 2=>.extP dO | 3=>.extP Y | _=>.done
instance {s:ℕ}:Fintype (d6 s):=
 Fintype.ofEquiv (d7 s) ⟨d9,d8,λ x=>by
  rcases x with ⟨q,d,i⟩ | ⟨q,h⟩ | ⟨q,d,b⟩ | i
  . fin_cases i<;>rfl
  . rfl
  . rfl
  . fin_cases i<;>rfl,λ x=>by cases x with | extP b=>cases b<;>rfl | _=>rfl⟩
def da{s:ℕ}(M:ea s):cn 12 where
 Q:=d6 s;start:=.pop1 0 dO;done:=.done
 prog
  | .pop1 q d=>.pop (d5 d) (.step q N) (.pop2F q d) (.pop2T q d)
  | .pop2F q d=>.pop (d5 d) (.step q N) (.step q N) (.step q N)
  | .pop2T q d=>.pop (d5 d) (.step q N) (.step q (D dO)) (.step q (D Y))
  | .step q hd=>match M q hd with
   | none=>match hd with | none=>.goto .done | some b=>.push 7 b .ext1
   | some (q',.write a)=>.goto (.step q' a)
   | some (q',.move d)=>
    let c:=match d with | .right=>Y | .left=>dO
    match hd with
    | none=>.push (d5 c) dO (.push1 q' c dO)
    | some false=>.push (d5 c) dO (.push1 q' c Y)
    | some true=>.push (d5 c) Y (.push1 q' c Y)
  | .push1 q d b=>.push (d5 d) b (.pop1 q (!d))
  | .ext1=>.pop 9 .done .done .ext2
  | .ext2=>.pop 9 .done (.extP dO) (.extP Y)
  | .extP b=>.push 7 b .ext1
  | .done=>.halt
 hdone:=rfl
def db{s:ℕ}(M:ea s):cn 12:=I (cK 0 9 B 2) (I (da M) (I (cE 8) (I (cE 9) (cG 7 6))))
lemma dc{s:ℕ}(M:ea s)(n t:ℕ)(R:e7)(hout:OutputsWithin M (Z n Y) R t):(db M).v (au 12 n) (V (au 12 n) 6 R) (24*n+20*t+8*R.length+30):=by
 let S0:=au 12 n;let P:=(da M).prog;let c (S:ao 12) l r:=V (V S 8 l) 9 r;have hflat:∀ k,(Z k (D Y)).flatMap d1=Z (2*k) Y:=λ k=>by
  induction k with | zero=>rfl | succ k ih=>simp[Zs,d1,ih,Nat.mul_succ]
 have hInitR:(cK 0 9 B 2).v S0 (V S0 9 ((Z n (D Y)).flatMap d1)) (2*(8*n+4)):=(by simpa[S0,hflat] using cL 0 9 B 2 n S0 (by simp[S0]) (by simp[S0]));let S1:=V S0 9 ((Z n (D Y)).flatMap d1);have hPop:∀(d:ee) q (S:ao 12),d4 (S (d5 d))->∃ r',d4 r'/\r'.length<=(S (d5 d)).length/\d2 r'=(d2 (S (d5 d))).tail/\ ar P (.pop1 q d,S) (.step q (d2 (S (d5 d))).head,V S (d5 d) r') 2:=by
  intro d q S ⟨y,x⟩;cases y with
  | nil=>
   simp only[flatMap_nil] at x;refine ⟨[],⟨[],rfl⟩,by simp,by simp[x,d2],?_⟩
   rw[<- x,Ve];exact (ar.s (by simp[P,da,x,d2];rfl)).m
  | cons a y=>
   refine ⟨y.flatMap d1,⟨y,rfl⟩,by simp[x,d1],by simp[x],?_⟩
   cases a with
   | none=>simpa[x] using (ar.s (c₂:=(.pop2F q d,V S (d5 d) (dO::y.flatMap d1))) (by simp[P,da,x,d1])).t (ar.s (by simp[P,da]))
   | some b=>
    cases hb : b<;>simpa[x,hb] using (ar.s (c₂:=(.pop2T q d,V S (d5 d) (b::y.flatMap d1))) (by simp[P,da,x,d1,hb])).t (ar.s (by simp[P,da,hb]))
 have W:∀ y:E A,d2 (y.flatMap d1)=ef y:=λ y=>by
  induction y with | nil=>rfl | cons a y ih=>simp[ih,ListBlank.cons_mk]
 obtain ⟨r0,hr0wf,hr0len,hr0dec,hpop0⟩:=hPop dO 0 S1 ⟨Z n (D Y),by simp[S1,d5]⟩;simp only[d5] at hr0len hr0dec hpop0;let c0:TM0.Cfg A (J (s+1)):=TM0.init ((Z n Y).map D);have hc0H:(d2 (S1 9)).head=c0.Tape.head:=(by simp[S1,W,c0,TM0.init,Tape.mk₁,Tape.mk₂,Tape.mk']);have hc0R:d2 r0=c0.Tape.right:=(by rw[hr0dec];simp[S1,W,c0,TM0.init,Tape.mk₁,Tape.mk₂,Tape.mk']);rw[hc0H] at hpop0;rcases hout with ⟨z,⟨⟨⟨F,heval⟩,hle⟩⟩,hhalt,hright⟩
 have hsteps:F<=t:=hle;have hsim:∀ m (c₁ c₂:TM0.Cfg A (J (s+1))) (S:ao 12),(λ v=>v.bind (TM0.step M))^[m] (D c₁)=D c₂->d4 (S 8)/\d4 (S 9)/\d2 (S 8)=c₁.Tape.left/\d2 (S 9)=c₁.Tape.right->∃ l' r',(d4 l'/\d4 r'/\d2 l'=c₂.Tape.left/\d2 r'=c₂.Tape.right)/\ l'.length<=(S 8).length+2*m/\r'.length<=(S 9).length+2*m/\ ar P (.step c₁.q c₁.Tape.head,S) (.step c₂.q c₂.Tape.head,c S l' r') (4*m):=by
  intro m;induction m with
  | zero=>
   intro c₁ c₂ S h hI;simp only[dZ,eo] at h;subst h;refine ⟨S 8,S 9,hI,by omega,by omega,?_⟩
   simp only[c,Ve];exact ar.refl _ _
  | succ m ih=>
   intro c₁ c₂ S h ⟨hwl,hwr,hL,hR⟩;rw[dY] at h;cases hs : TM0.step M c₁ with
   | none=>simp only[ep,hs] at h;rw[a0] at h;cases h
   | some mid=>
    simp only[ep,hs] at h;simp only[TM0.step,Option.map_eq_some_iff] at hs;rcases hs with ⟨⟨q',act⟩,hM,hmid⟩
    have h1:∃ l1 r1,(d4 l1/\d4 r1/\d2 l1=mid.Tape.left/\d2 r1=mid.Tape.right)/\ l1.length<=(S 8).length+2/\r1.length<=(S 9).length+2/\ ar P (.step c₁.q c₁.Tape.head,S) (.step mid.q mid.Tape.head,c S l1 r1) 4:=by
     subst hmid;cases act with
     | write a'=>
      refine ⟨S 8,S 9,⟨hwl,hwr,hL,hR⟩,by omega,by omega,?_⟩
      simp only[c,Ve];exact (ar.s (by simp[P,da,hM,Tape.write])).m
     | move d=>
      let rd:=match d with | .right=>Y | .left=>dO
      have hpush:ar P (.step c₁.q c₁.Tape.head,S) (.pop1 q' (!rd),V S (d5 rd) (d1 c₁.Tape.head++S (d5 rd))) 2:=by
       cases hh : c₁.Tape.head with
       | none=>
        rw[hh] at hM;exact (ar.s (c₂:=(.push1 q' rd dO,V S (d5 rd) (dO::S (d5 rd)))) (by cases d<;>simp[P,da,hM,rd])).t (ar.s (by cases d<;>simp[P,da,d1,rd]))
       | some b=>
        rw[hh] at hM;cases hb : b <;>
         exact (ar.s (c₂:=(.push1 q' rd Y,V S (d5 rd) (b::S (d5 rd)))) (by rw[hb] at hM;cases d<;>simp[P,da,hM,rd,hb])).t (ar.s (by cases d<;>simp[P,da,d1,rd,hb]))
      have hlen2:(d1 c₁.Tape.head).length=2:=by cases c₁.Tape.head with | none=>rfl | some b=>cases b<;>rfl
      cases d with
      | right=>
       let Sa:=V S 8 (d1 c₁.Tape.head++S 8);obtain ⟨r1,hr1wf,hr1len,hr1dec,hpr⟩:=hPop dO q' Sa (by simpa[Sa,d5] using hwr);simp only[d5] at hr1len hr1dec hpr;have hSaR:d2 (Sa 9)=c₁.Tape.right:=(by simp[Sa,hR]);refine ⟨d1 c₁.Tape.head++S 8,r1,⟨by rcases hwl with ⟨y,x⟩;exact ⟨c₁.Tape.head::y,by simp[x]⟩,hr1wf,by simp[Tape.move,hL],by rw[hr1dec,hSaR];rfl⟩,by simp[hlen2];omega,by simp[Sa] at hr1len;omega,?_⟩
       rw[hSaR] at hpr;exact (hpush.t hpr).m
      | left=>
       let Sa:=V S 9 (d1 c₁.Tape.head++S 9);obtain ⟨l1,hl1wf,hl1len,hl1dec,hpl⟩:=hPop Y q' Sa (by simpa[Sa,d5] using hwl);simp only[d5] at hl1len hl1dec hpl;have hSaL:d2 (Sa 8)=c₁.Tape.left:=(by simp[Sa,hL]);have hUpd:V Sa 8 l1=c S l1 (d1 c₁.Tape.head++S 9):=by funext j;fin_cases j<;>simp[Sa,c]
       rw[hSaL,hUpd] at hpl;refine ⟨l1,d1 c₁.Tape.head++S 9,⟨hl1wf,by rcases hwr with ⟨y,x⟩;exact ⟨c₁.Tape.head::y,by simp[x]⟩,by rw[hl1dec,hSaL];rfl,by simp[Tape.move,hR]⟩,by simp[Sa] at hl1len;omega,by simp[hlen2];omega,(hpush.t hpl).m⟩
    obtain ⟨l1,r1,⟨hwl1,hwr1,hdL1,hdR1⟩,hl1,hr1,hst1⟩:=h1;let Sm:=c S l1 r1;obtain ⟨l2,r2,hI2,hl2,hr2,hrest⟩:=ih mid c₂ Sm h ⟨by simp[Sm,c,hwl1],by simp[Sm,c,hwr1],by simp[Sm,c,hdL1],by simp[Sm,c,hdR1]⟩;have hEq:c Sm l2 r2=c S l2 r2:=by funext j;fin_cases j<;>simp[Sm,c]
    rw[hEq] at hrest;simp[Sm,c] at hl2 hr2;exact ⟨l2,r2,hI2,by omega,by omega,(hst1.t hrest).m⟩
 let L:=V S1 9 r0;obtain ⟨lz,rz,⟨_,hwrz,_,hrzd⟩,hlzl,hrzl,hrunSim⟩:=hsim F c0 z L heval ⟨by simp[L,S1,S0];exact ⟨[],rfl⟩,by simp[L,hr0wf],by simp[L,S1,S0,d2,c0,TM0.init,Tape.mk₁,Tape.mk₂,Tape.mk'],by simp[L,hc0R]⟩;have C:M z.q z.Tape.head=N:=(by simp only[TM0.step,Option.map_eq_none_iff] at hhalt;exact hhalt);let e (S:ao 12) (g w:e7):=V (V S 9 g) 7 (O w++S 7);have hExt:∀(w:e7) (S:ao 12),d4 (S 9)->d2 (S 9)=ef (w.map D)->∃ g,g.length<=(S 9).length/\ar P (.ext1,S) (.done,e S g w) (3*w.length+2):=by
  intro w;induction w with
  | nil=>
   intro S ⟨y,x⟩ hdec;cases y with
   | nil=>
    simp only[flatMap_nil] at x;refine ⟨[],by simp,?_⟩
    rw[show e S [] []=S by dsimp[e];rw[<- x,Ve];simp[Ve]];exact (ar.s (by simp[P,da,x])).m
   | cons a y=>
    have hh:=e5 ex hdec;simp[x] at hh;have ha:a=N:=hh;subst ha;refine ⟨dO::y.flatMap d1,by simp[x,d1],?_⟩
    rw[show e S (dO::y.flatMap d1) []=V S 9 (dO::y.flatMap d1) by simp[e,Ve]];exact (ar.s (by simp[P,da,x,d1])).m
  | cons b w ih=>
   intro S ⟨y,x⟩ hdec;cases y with
   | nil=>have hh:=e5 ex hdec;simp[x,d2] at hh
   | cons a y=>
    have hh:=e5 ex hdec;have ht:=e5 ListBlank.tail hdec;simp[x,<- ListBlank.cons_mk] at hh ht;subst hh;let Sa:=V S 9 (b::y.flatMap d1);let Sb:=V S 9 (y.flatMap d1);let Sc:=V Sb 7 (b::Sb 7);have h3:ar P (.ext1,S) (.ext1,Sc) 3:=by
     cases hb : b<;>exact (ar.s (c₂:=(.ext2,Sa)) (by simp[P,da,x,d1,Sa,hb])).t ((ar.s (c₂:=(.extP b,Sb)) (by simp[P,da,Sa,Sb,hb])).t (ar.s (by simp[P,da,Sc,hb])))
    obtain ⟨g,hrl,hr⟩:=ih Sc (by simp[Sc,Sb];exact ⟨y,rfl⟩) (by simp[Sc,Sb];exact ht);have hEq:e Sc g w=e S g (b::w):=by funext j;fin_cases j<;>simp[e,Sc,Sb]
    rw[hEq] at hr;have hlenS:(Sc 9).length<=(S 9).length:=(by simp[Sc,Sb,x,d1]);exact ⟨g,le_trans hrl hlenS,(h3.t hr).m (by simp;omega)⟩
 let Sz:=c L lz rz;have hFinish:∃ g,g.length<=rz.length/\ar P (.step z.q z.Tape.head,Sz) (.done,e Sz g R) (3*R.length+3):=by
  cases R with
  | nil=>
   have hh:=e5 ex hright;simp[Tape.right₀] at hh;have hh':z.Tape.head=N:=hh;rw[hh'] at C;refine ⟨rz,le_rfl,?_⟩
   rw[show e Sz rz []=Sz by simp[e,Sz,c,Ve]];exact (ar.s (by simp[P,da,C,hh'])).m
  | cons b w=>
   have hh:=e5 ex hright;have ht:=e5 ListBlank.tail hright;simp only[Tape.right₀,map_cons,<- ListBlank.cons_mk,ListBlank.head_cons,ListBlank.tail_cons] at hh ht;rw[hh] at C;let Sz1:=V Sz 7 (b::Sz 7);have hs0:ar P (.step z.q z.Tape.head,Sz) (.ext1,Sz1) 1:=ar.s (by simp[P,da,C,hh,Sz1]);obtain ⟨g,hrl,hr⟩:=hExt w Sz1 (by simp[Sz1,Sz,c,hwrz]) (by simp[Sz1,Sz,c,hrzd,ht]);have hEq:e Sz1 g w=e Sz g (b::w):=by funext j;fin_cases j<;>simp[e,Sz1]
   rw[hEq] at hr;exact ⟨g,by simpa[Sz1,Sz,c] using hrl,(hs0.t hr).m (by simp;omega)⟩
 obtain ⟨g,hreml,hfin⟩:=hFinish;let S2:=e Sz g R;have hp2:(da M).v S1 S2 (4*F+3*R.length+5):=(hpop0.t (hrunSim.t hfin)).m;have hp3:=cF 8 S2;let S3:=V S2 8 [];have hp4:=cF 9 S3;let S4:=V S3 9 [];have hp5:=cH 7 6 S4;have hEnd:V (V S4 7 []) 6 (O (S4 7)++S4 6)=V S0 6 R:=by
  funext j;fin_cases j<;>simp[S4,S3,S2,e,Sz,c,L,S1,S0]
 rw[hEnd] at hp5;have hS1len:(S1 9).length=2*n:=(by simp[S1,hflat]);have hl2:(S2 8).length<=2*F:=(by simp[S2,e,Sz,c];simp[L,S1,S0] at hlzl;omega);have hr3:(S3 9).length<=2*n+2*F:=(by simp[S3,S2,e];simp[L] at hrzl;omega);have hb4:(S4 7).length=R.length:=(by simp[S4,S3,S2,e,Sz,c,L,S1,S0]);exact (K hInitR (K hp2 (K hp3 (K hp4 hp5)))).m (by rw[hb4];omega)
def dd(off:ℕ):ℕ->e7
 | 0=>[] | i+1=>dd off i++(U 3++U i++U (off+i))
def de(off:ℕ){w:ℕ}:e6 w->e7
 | .rnand g=>U 0++U (off+g.a.val)++U (off+g.b.val)++U (off+g.dst.val)
 | .H q=>U 1++U (off+q.val) | .T q=>U 2++U (off+q.val)
 | .CNOT c t=>U 3++U (off+c.val)++U (off+t.val)
def df(w q:ℕ):bR->ℕ | .blk r=>r.val*w+q | .ext j=>5*w+j.val
def dg(w q:ℕ):E bS->e7
 | []=>[]
 | (wa,wb,d)::gs=>(U 0++U (df w q wa)++U (df w q wb)++U (5*w+d.val))++dg w q gs
lemma dh(x y:ℕ):Z y Y++Z x Y=Z (x+y) Y:=by rw[<- Za,ei]
lemma di(x y:ℕ):(O (U y))++Z x Y=O (U (x+y)):=by simp[field,<- replicate_add,ei]
lemma dj{w:ℕ}(g:e6 w):g.code.length<=3*w+10:=by
 cases g with
 | rnand g=>simp[QGate.code,Nand.code,field];have:=g.a.isLt;have:=g.b.isLt;have:=g.dst.isLt;omega
 | H q=>simp[QGate.code,field];have:=q.isLt;omega
 | T q=>simp[QGate.code,field];have:=q.isLt;omega
 | CNOT c t=>simp[QGate.code,field];have:=c.isLt;have:=t.isLt;omega
lemma dk{w:ℕ}(c:E (e6 w)):(c.flatMap dQ).length<=c.length*(3*w+10):=by
 induction c with | nil=>simp | cons g c ih=>simp only[dT,dV,length_cons];have:=dj g;nlinarith
def dl:cn 12:=I (cI 5 o B) (I (cR 6 o 7) (cs o dO))
lemma dm(S:ao 12)(d x:ℕ)(c:e7)(g:S 6=U x++c)(k:S 5=Z d Y)(y:S B=[]):dl.v S (V (V (V S 6 c) 7 (O (U x)++S 7)) o (O (U (d+x))++S o)) (8*d+5*x+9):=by
 have r:=cJ 5 o B S d;let S1:=V S o (Z d Y++S o);have w:=cS 6 o 7 S1 x c;let S2:=V (V (V S1 6 c) o (Z x Y++S1 o)) 7 (O (U x)++S1 7);have h:=ct o dO S2;have e:V S2 o (dO::S2 o)=V (V (V S 6 c) 7 (O (U x)++S 7)) o (O (U (d+x))++S o):=by
  funext j;fin_cases j<;>simp[S2,S1,field,<- append_assoc,<- replicate_add,ei]
 rw[e] at h;exact (K r (K w h)).m
def dn:cn 12:=
 let d:=I dl dl;let e:=I dl d;let c:=cq 12
 I (I (cR 6 10 7) (cO 10 o B)) (cu 10 e c (cu 10 dl c (cu 10 dl c d)))
lemma dp{w:ℕ}(g:e6 w)(S:ao 12)(C:ℕ)(d:e7)(y:S 6=g.code++d:=by simp+zetaDelta [*])(hoff:S 5=Z C Y:=by simp+zetaDelta [*])(htag:S 10=[]:=by simp+zetaDelta [*])(ht1:S B=[]:=by simp+zetaDelta [*]):dn.v S (V (V (V S 6 d) 7 (g.code.reverse++S 7)) o (O (de C g)++S o)) (24*C+15*w+90):=by
 let h:ao 12->ℕ->e7->ao 12:=λ T x r=>
  V (V (V T 6 r) 7 (O (U x)++T 7)) o (O (U (C+x))++T o)
 let k:ℕ->e7->ao 12:=λ e r1=>
  V (V (V (V S 6 r1) 10 (Z e Y)) 7 (O (U e)++S 7)) o (O (U e)++S o)
 have F:∀ T x r (hc:T 6=U x++r:=by simp+zetaDelta [*]) (ho:T 5=Z C Y:=by simp+zetaDelta [*]) (ht:T B=[]:=by simp+zetaDelta [*]),dl.v T (h T x r) (8*C+5*x+9):=λ T x r hc ho ht=>
  dm T C x r hc ho ht
 have hTE:∀(e:ℕ) (r1:e7),S 6=U e++r1->(I (cR 6 10 7) (cO 10 o B)).v S (k e r1) (15*e+9):=by
  intro e r1 hc0;have h1:=cS 6 10 7 S e r1 hc0;let S1:=V (V (V S 6 r1) 10 (Z e Y++S 10)) 7 (O (U e)++S 7);have h2:=cQ 10 o B S1 e;have hE:V S1 o (O (U e)++S1 o)=k e r1:=by funext j;fin_cases j<;>simp[S1,k,htag]
  rw[hE] at h2;exact (K h1 h2).m
 let z (g':e6 w):=V (V (V S 6 d) 7 (g'.code.reverse++S 7)) o (O (de C g')++S o);cases g with
 | rnand g=>
  let r2:=U g.b.val++(U g.dst.val++d);let r3:=U g.dst.val++d;have L:=hTE 0 (U g.a.val++r2) (by simpa[QGate.code,Nand.code,r2,dR] using y);let S2:=k 0 (U g.a.val++r2);let M:=h S2 g.a.val r2;let S3b:=h M g.b.val r3;have h3:=K (F S2 g.a.val r2) (K (F M g.b.val r3) (F S3b g.dst.val d));have R:h S3b g.dst.val d=z (.rnand g):=by
   funext j;fin_cases j<;>simp[z,S3b,M,h,S2,k,QGate.code,Nand.code,de,htag]
  rw[R] at h3;have:=g.a.isLt;have:=g.b.isLt;have:=g.dst.isLt;exact (K L (cv h3)).m
 | H q=>
  have L:=hTE 1 (U q.val++d) (by simpa[QGate.code,dR] using y);let S2:=k 1 (U q.val++d);let S2':=V S2 10 [];have h3a:=F S2' q.val d;have R:h S2' q.val d=z (.H q):=by
   funext j;fin_cases j<;>simp[z,h,S2',S2,k,QGate.code,de,htag]
  rw[R] at h3a;have:=q.isLt;exact (K L (cw (cv h3a))).m
 | T q=>
  have L:=hTE 2 (U q.val++d) (by simpa[QGate.code,dR] using y);let S2:=k 2 (U q.val++d);let S2a:=V S2 10 [Y];let W:=V S2a 10 [];have h3a:=F W q.val d;have R:h W q.val d=z (.T q):=by
   funext j;fin_cases j<;>simp[z,h,W,S2a,S2,k,QGate.code,de,htag]
  rw[R] at h3a;have:=q.isLt;exact (K L (cw (cw (cv h3a)))).m
 | CNOT c t=>
  let r2:=U t.val++d;have L:=hTE 3 (U c.val++r2) (by simpa[QGate.code,r2,dR] using y);let S2:=k 3 (U c.val++r2);let S2a:=V S2 10 [Y,Y];let W:=V S2a 10 [Y];let S2c:=V W 10 [];let M:=h S2c c.val r2;have h3:=K (F S2c c.val r2) (F M t.val d);have R:h M t.val d=z (.CNOT c t):=by
   funext j;fin_cases j<;>simp[z,M,h,S2c,W,S2a,S2,k,QGate.code,de,htag]
  rw[R] at h3;have:=c.isLt;have:=t.isLt;exact (K L (cw (cw (cw h3)))).m
def dq:cn 12:=I (cI 3 9 B) (I (cx 9 (cq 12) dn) (cG 7 6))
lemma dr{w:ℕ}(e:E (e6 w))(S:ao 12)(d:ℕ)(hl:S 3=Z e.length Y:=by simp+zetaDelta [*])(hcode:S 6=e.flatMap dQ:=by simp+zetaDelta [*])(hoff:S 5=Z d Y:=by simp+zetaDelta [*])(hbak:S 7=[]:=by simp+zetaDelta [*])(hsr:S 9=[]:=by simp+zetaDelta [*])(htag:S 10=[]:=by simp+zetaDelta [*])(ht1:S B=[]:=by simp+zetaDelta [*]):dq.v S (V S o (O (e.flatMap (de d))++S o)) (e.length*(24*d+24*w+140)+10):=by
 have R:=cJ 3 9 B S e.length;let S1:=V S 9 (Z e.length Y++S 9);let r:ao 12->E (e6 w)->ao 12:=λ S0 l=>
  V (V (V (V S0 9 []) 6 []) 7 (O (l.flatMap dQ)++S0 7)) o (O (l.flatMap (de d))++S0 o)
 have y:∀(l:E (e6 w)) (S0:ao 12) (c:S0 9=Z l.length Y:=by simp+zetaDelta [*]) (x:S0 6=l.flatMap dQ:=by simp+zetaDelta [*]) (z:S0 5=Z d Y:=by simp+zetaDelta [*]) (C:S0 10=[]:=by simp+zetaDelta [*]) (M:S0 B=[]:=by simp+zetaDelta [*]),(cx 9 (cq 12) dn).v S0 (r S0 l) (l.length*(24*d+15*w+92)+1):=by
  intro l;induction l with
  | nil=>
   intro S0 c x _ _ _;have h:r S0 []=S0:=by simp only[length_nil,Zz,flatMap_nil] at c x;funext j;fin_cases j<;>simp[r,c,x]
   rw[h];exact (cy (by simpa using c)).m (by simp)
  | cons g l ih=>
   intro S0 c x z C M;have F:S0 9=Y::Z l.length Y:=(by simpa[Zs] using c);let L:=V S0 9 (Z l.length Y);have hb:=dp g L d (l.flatMap dQ);let W:=V (V (V L 6 (l.flatMap dQ)) 7 (g.code.reverse++L 7)) o (O (de d g)++L o);have hr:=ih W;have h:r W l=r S0 (g::l):=by funext j;fin_cases j<;>simp[r,W,L]
   rw[h] at hr;exact (cA F hb hr).m (by simp only[length_cons];nlinarith)
 have h2:=y e S1;let S2:=r S1 e;have h3:=cH 7 6 S2;have h:V (V S2 7 []) 6 (O (S2 7)++S2 6)=V S o (O (e.flatMap (de d))++S o):=by
  funext j;fin_cases j<;>simp[S2,r,S1,hcode,hbak,hsr]
 rw[h] at h3;have k:(S2 7).length<=e.length*(3*w+10):=by have R:S2 7=O (e.flatMap dQ):=(by simp[S2,r,S1,hbak]);rw[R,Ol];exact dk e
 exact (K R (K h2 h3)).m (by nlinarith [k])
def ds:cn 12:=I (cI 0 9 B) (I (cx 9 (cq 12) (I (cM o (U 3)) (I (cO 8 o B) (I (cI 5 o B) (I (cO 8 o B) (cs 8 Y)))))) (cE 8))
lemma dt(n g:ℕ)(S:ao 12)(hn:S 0=Z n Y:=by simp+zetaDelta [*])(hoff:S 5=Z g Y:=by simp+zetaDelta [*])(hsl:S 8=[]:=by simp+zetaDelta [*])(hsr:S 9=[]:=by simp+zetaDelta [*])(ht1:S B=[]:=by simp+zetaDelta [*]):ds.v S (V S o (O (dd g n)++S o)) (n*(16*n+8*g+45)+10):=by
 have h1:=cJ 0 9 B S n;let S1:=V S 9 (Z n Y++S 9);let F:=I (cM o (U 3)) (I (cO 8 o B) (I (cI 5 o B) (I (cO 8 o B) (cs 8 Y))));let d (S0:ao 12) (k:ℕ) (c:e7):=V (V (V S0 9 []) 8 (Z k Y)) o (O (dd g k)++c);have y:∀(e i:ℕ) (c:e7) (S0:ao 12) (h:S0 9=Z e Y:=by simp+zetaDelta [*]) (w:S0 8=Z i Y:=by simp+zetaDelta [*]) (C:S0 5=Z g Y:=by simp+zetaDelta [*]) (ht10:S0 B=[]:=by simp+zetaDelta [*]) (hout0:S0 o=O (dd g i)++c),(cx 9 (cq 12) F).v S0 (d S0 (i+e) c) (e*(16*(i+e)+8*g+32)+1):=by
  intro e;induction e with
  | zero=>
   intro i c S0 h w _ _ hout0;have r:d S0 (i+0) c=S0:=by funext j;fin_cases j<;>simp[d,h,w,hout0]
   rw[r];exact (cy (by simpa using h)).m (by simp)
  | succ e ih=>
   intro i c S0 h w C ht10 hout0;have L:S0 9=Y::Z e Y:=(by simpa[Zs] using h);let M:=V S0 9 (Z e Y);have hb1:=cN o (U 3) M;let R:=V M o (O (U 3)++M o);have hb2:=cQ 8 o B R i;let W:=V R o (O (U i)++R o);have hb3:=cJ 5 o B W g;let Sd:=V W o (Z g Y++W o);have hb4:=cQ 8 o B Sd i;let Se:=V Sd o (O (U i)++Sd o);have hb5:=ct 8 Y Se;let Sf:=V Se 8 (Y::Se 8);have hb:=K hb1 (K hb2 (K hb3 (K hb4 hb5)));have z:Sf o=O (dd g (i+1))++c:=(by simp only[Sf,Se,Sd,W,R,M,cZ,ite_true,ite_false,hout0,dd,Oa];rw[<- append_assoc,<- append_assoc,<- append_assoc,di];simp);have hr:=ih (i+1) c Sf (hout0:=z);have r:d Sf (i+1+e) c=d S0 (i+(e+1)) c:=by
    have hadd:i+1+e=i+(e+1):=(by omega);rw[hadd];funext j;fin_cases j<;>simp[d,Sf,Se,Sd,W,R,M]
   rw[r] at hr;have hfl3:(U 3).length=4:=rfl;exact (cA L hb hr).m (by rw[hfl3];nlinarith)
 have h2:=y n 0 (S o) S1 (hout0:=by simp[S1,dd]);let S2:=d S1 (0+n) (S o);have h3:=cF 8 S2;have r:V S2 8 []=V S o (O (dd g n)++S o):=by
  funext j;fin_cases j<;>simp[S2,d,S1,hsl,hsr]
 rw[r] at h3;have x:(S2 8).length=n:=(by simp[S2,d]);exact (K h1 (K h2 h3)).m (by rw[x];nlinarith)
def du:bR->cn 12
 | .blk r=>I (cK 4 o B r.val) (cO 2 o B)
 | .ext j=>I (cI 5 o B) (cM o (U j.val))
lemma dv(g:bR)(w q:ℕ)(h:q<=w)(S:ao 12)(y:S 4=Z w Y:=by simp+zetaDelta [*])(hq:S 2=Z q Y:=by simp+zetaDelta [*])(hoff:S 5=Z (5*w) Y:=by simp+zetaDelta [*])(ht1:S B=[]:=by simp+zetaDelta [*]):(du g).v S (V S o (O (U (df w q g))++S o)) (40*w+70):=by
 cases g with
 | blk r=>
  have e:=cL 4 o B r.val w S;let S1:=V S o (Z (r.val*w) Y++S o);have d:=cQ 2 o B S1 q;have c:V S1 o (O (U q)++S1 o)=V S o (O (U (df w q (.blk r)))++S o):=(by simp only[S1,df,Vs,Vi];rw[<- append_assoc,di]);rw[c] at d;have k:=r.isLt;exact (K e d).m (by nlinarith [h,k])
 | ext j=>
  have e:=cJ 5 o B S (5*w);let S1:=V S o (Z (5*w) Y++S o);have d:=cN o (U j.val) S1;have c:V S1 o (O (U j.val)++S1 o)=V S o (O (U (df w q (.ext j)))++S o):=(by simp only[S1,df,Vs,Vi];rw[<- append_assoc,di]);rw[c] at d;have x:=j.isLt;exact (K e d).m (by simp only[field,dV,dW,length_singleton];omega)
def dw(g:bS):cn 12:=I (cM o (U 0)) (I (du g.1) (I (du g.2.1) (du (.ext g.2.2))))
def dx:E bS->cn 12
 | []=>cq 12 | g::gs=>I (dw g) (dx gs)
lemma dy(e:E bS)(w q:ℕ)(r:q<=w)(S:ao 12)(C:S 4=Z w Y:=by simp+zetaDelta [*])(hq:S 2=Z q Y:=by simp+zetaDelta [*])(hoff:S 5=Z (5*w) Y:=by simp+zetaDelta [*])(ht1:S B=[]:=by simp+zetaDelta [*]):(dx e).v S (V S o (O (dg w q e)++S o)) (e.length*(120*w+220)):=by
 let mk (c:e7):=V S o c;have j:∀ c (mw:bR),(du mw).v (mk c) (mk (O (U (df w q mw))++c)) (40*w+70):=λ c mw=>(by simpa[mk,Vs,Vi] using dv mw w q r (mk c));have k:∀ e c,(dx e).v (mk c) (mk (O (dg w q e)++c)) (e.length*(120*w+220)):=by
  intro e;induction e with
  | nil=>intro c;simpa[dx,dg] using cr (mk c)
  | cons g e ih=>
   intro c;rcases g with ⟨y,z,d⟩
   have x:(cM o (U 0)).v (mk c) (mk (O (U 0)++c)) 2:=(by simpa[mk,field,Vs,Vi] using cN o (U 0) (mk c));have h:=K x (K (j _ y) (K (j _ z) (j _ (.ext d))))
   simpa only [dx,dw,dg,df,Oa,dR] using (K h (ih _)).m (by simp;nlinarith)
 simpa[mk,Ve] using k e (S o)
def dz{s:ℕ}(M:ea s):cn 12:=I (db M) (I (cR 6 1 7) (I (cR 6 2 7) (I (cR 6 3 7) (I (cE 7) (I (cI 0 4 B) (cI 1 4 B))))))
def dA:cn 12:=
 let c (r1 r2:cT) G c2 d:=I (cK r1 o B G) (I (cK r2 o B c2) (cM o (U d)))
 I (c 0 1 4 5 30) (I (c 0 4 0 5 29) (c 0 3 4 5 30))
def dB:cn 12:=
 let c:=I (cI 4 5 B) ds
 I c (I c (I c (I c (cE 5))))
def dC:cn 12:=
 let c:=I dq (cI 4 5 B)
 I c (I c (I c (I c c)))
def dD{s:ℕ}(M:ea s)(c:E bS):cn 12:=I (dz M) (I dA (I dB (I dC (dx c))))
def dE{n:ℕ}(C:e9 e6 n)(c:E bS):e7:=
 let w:=n+C.ancillas
 U (4*n+5*C.ancillas+30)++U (5*w+29)++U (4*n+5*C.gates.length+30)++
 (dd (1*w) n++dd (2*w) n++dd (3*w) n++dd (4*w) n)++
 (C.gates.flatMap (de (0*w))++C.gates.flatMap (de (1*w))++C.gates.flatMap (de (2*w))++C.gates.flatMap (de (3*w))++C.gates.flatMap (de (4*w)))++dg w C.output.val c
lemma dF{s:ℕ}(M:ea s)(x:E bS){n tM:ℕ}(C:e9 e6 n)(hM:OutputsWithin M (Z n Y) (C.code dQ) tM):∃ k,(dD M x).v (au 12 n) k (30*tM+1000*(n+C.ancillas+C.gates.length+x.length+10)^2)/\ (O (k o))=dE C x:=by
 let a:=C.ancillas;let q:=C.output.val;let L:=C.gates.length;let w:=n+a;have hqw:q<=w:=Nat.le_of_lt C.output.isLt;have S:(C.code dQ).length<=a+q+L+L*(3*w+10)+3:=by simp only[Program.code,field,dV,dW,length_singleton];have:=dk C.gates;dsimp[a,q,L,w] at*;omega
 let c:ao 12:=λ j=>
  if j.val=0 then Z n Y else if j.val=1 then Z a Y else if j.val=2 then Z q Y
  else if j.val=3 then Z L Y else if j.val=4 then Z w Y else if j.val=6 then C.gates.flatMap dQ else []
 have hP1:(dz M).v (au 12 n) c (20*tM+40*(n+a+L+5)^2):=by
  have hp0:=dc M n tM (C.code dQ) hM;let S0:=V (au 12 n) 6 (C.code dQ);let r3:=C.gates.flatMap dQ;let r2:=U L++r3;let r1:=U q++r2;have hc0:S0 6=U a++r1:=(by simp[S0,Program.code,a,q,L,r1,r2,r3]);have hp1:=cS 6 1 7 S0 a r1 hc0;let S1:=V (V (V S0 6 r1) 1 (Z a Y++S0 1)) 7 (O (U a)++S0 7);have hp2:=cS 6 2 7 S1 q r2;let S2:=V (V (V S1 6 r2) 2 (Z q Y++S1 2)) 7 (O (U q)++S1 7);have hp3:=cS 6 3 7 S2 L r3;let S3:=V (V (V S2 6 r3) 3 (Z L Y++S2 3)) 7 (O (U L)++S2 7);have hp3c:=cF 7 S3;let S3c:=V S3 7 [];have hp4:=cJ 0 4 B S3c n;let S4:=V S3c 4 (Z n Y++S3c 4);have hp5:=cJ 1 4 B S4 a;have hS5:V S4 4 (Z a Y++S4 4)=c:=by
   funext j;fin_cases j<;>simp[S4,S3c,S3,S2,S1,S0,c,r3,w,ei]
  rw[hS5] at hp5;have hbl:(S3 7).length=L+q+a+3:=(by simp[S3,S2,S1,S0,field];omega);exact (K hp0 (K hp1 (K hp2 (K hp3 (K hp3c (K hp4 hp5)))))).m (by
   have hcl:=S;have hq':=hqw;rw[hbl];dsimp[w] at hcl hq';nlinarith [hcl,hq'])
 let f1:=U (4*n+5*a+30);let f2:=U (5*w+29);let f3:=U (4*n+5*L+30);let y:=f1++f2++f3;let e:ℕ->e7->ao 12:=λ off out=>V (V c 5 (Z off Y)) o (O out);have hP2:dA.v c (e 0 y) (120*(n+a+L)+300):=by
  have hF2:∀(r1 r2:cT) (G c2 v1 v2 d:ℕ) (g:e7) (h1:c r1=Z v1 Y:=by simp+zetaDelta [*]) (h2:c r2=Z v2 Y:=by simp+zetaDelta [*]) (hn1:r1≠o:=by decide) (hn2:r2≠o:=by decide) (hnt1:r1≠B:=by decide) (hnt2:r2≠B:=by decide),(I (cK r1 o B G) (I (cK r2 o B c2) (cM o (U d)))).v (V c o (O g)) (V c o (O (g++U (G*v1+c2*v2+d)))) (G*(8*v1+4)+c2*(8*v2+4)+2*(d+1)+2):=by
   intro r1 r2 G c2 v1 v2 d g h1 h2 hn1 hn2 hnt1 hnt2;let U0:=V c o (O g);have e1:=cL r1 o B G v1 U0 (by simp[U0,Vn hn1,h1]) (by simp[U0,c]) (hsd:=hn1) (hst:=hnt1);let U1:=V U0 o (Z (G*v1) Y++U0 o);have e2:=cL r2 o B c2 v2 U1 (by simp[U1,U0,Vn hn2,h2]) (by simp[U1,U0,c]) (hsd:=hn2) (hst:=hnt2);let U2:=V U1 o (Z (c2*v2) Y++U1 o);have e3:=cN o (U d) U2;have hE:V U2 o (O (U d)++U2 o)=V c o (O (g++U (G*v1+c2*v2+d))):=(by simp only[U2,U1,U0,Vs,Vi,Oa];congr 1;rw[<- append_assoc,<- append_assoc,dR (O (field d)),dh,di]);rw[hE] at e3;have hfl:(U d).length=d+1:=(by simp[field]);exact (K e1 (K e2 e3)).m (by rw[hfl];omega)
  have h1:=hF2 0 1 4 5 n a 30 [];rw[show V c o (O [])=c by funext j;fin_cases j<;>simp[c],nil_append] at h1
  have h2:=hF2 0 4 0 5 n w 29 f1;rw[Nat.zero_mul,Nat.zero_add] at h2;have h3:=hF2 0 3 4 5 n L 30 (f1++f2);rw[show V c o (O (f1++f2++f3))=e 0 y by funext j;fin_cases j<;>simp[e,y,c]] at h3
  exact (K h1 (K h2 h3)).m (by dsimp[w];omega)
 let cb:ℕ->e7:=λ r=>dd (r*w) n;let fg:ℕ->e7:=λ r=>C.gates.flatMap (de (r*w));let h:=y++cb 1++cb 2++cb 3++cb 4;have hP3:dB.v (e 0 y) (e 0 h) (200*(n+a+2)^2):=by
  have R:∀(r:ℕ) (g:e7),(I (cI 4 5 B) ds).v (e (r*w) g) (e ((r+1)*w) (g++cb (r+1))) (8*w+n*(16*n+8*((r+1)*w)+45)+14):=by
   intro r g;let M0:=e (r*w) g;let W:=e ((r+1)*w) g;have ha1:=cJ 4 5 B M0 w;have hMid:V M0 5 (Z w Y++M0 5)=W:=by funext j;fin_cases j<;>simp[M0,W,e,c];ring
   rw[hMid] at ha1;have ha2:=dt n ((r+1)*w) W;have hEnd:V W o (O (cb (r+1))++W o)=e ((r+1)*w) (g++cb (r+1)):=(by simp[W,e,<- reverse_append]);rw[hEnd] at ha2;exact (K ha1 ha2).m
  have hf1:=R 0 y;rw[show e (0*w) y=e 0 y by rw[Nat.zero_mul]] at hf1;have hclr:=cF 5 (e (4*w) h);have hClrEq:V (e (4*w) h) 5 []=e 0 h:=by funext j;fin_cases j<;>simp[e,c]
  rw[hClrEq] at hclr;have hclrLen:(e (4*w) h 5).length=4*w:=(by simp[e]);exact (K hf1 (K (R 1 _) (K (R 2 _) (K (R 3 _) hclr)))).m (by rw[hclrLen];dsimp[w];nlinarith)
 let z:=h++fg 0++fg 1++fg 2++fg 3++fg 4;have hP4:dC.v (e 0 h) (e (5*w) z) (500*(n+a+L+2)^2):=by
  have F:∀(r:ℕ) (g:e7),(I dq (cI 4 5 B)).v (e (r*w) g) (e ((r+1)*w) (g++fg r)) (L*(24*(r*w)+24*w+140)+8*w+14):=by
   intro r g;let M0:=e (r*w) g;let W:=e (r*w) (g++fg r);have hb1:=dr C.gates M0 (r*w);have hMid:V M0 o (O (fg r)++M0 o)=W:=(by simp[M0,W,e,<- reverse_append]);rw[hMid] at hb1;have hb2:=cJ 4 5 B W w;have hEnd:V W 5 (Z w Y++W 5)=e ((r+1)*w) (g++fg r):=by funext j;fin_cases j<;>simp[W,e,c];ring
   rw[hEnd] at hb2;exact (K hb1 hb2).m (by dsimp[L,w,a];omega)
  have hc1:=F 0 h;rw[show e (0*w) h=e 0 h by rw[Nat.zero_mul]] at hc1;exact (K hc1 (K (F 1 _) (K (F 2 _) (K (F 3 _) (F 4 _))))).m (by dsimp[w];nlinarith)
 have hP5:=dy x w q hqw (e (5*w) z);let k:=V (e (5*w) z) o (O (dg w q x)++e (5*w) z o);have hAll:=K hP1 (K hP2 (K hP3 (K hP4 hP5)));unfold dD;refine ⟨k,hAll.m (by dsimp[w,a,L];nlinarith),?_⟩
 have hOutEq:k o=O (dE C x):=(by simp only[k,e,Vs,<- Oa,z,h,cb,fg,y,f1,f2,f3,dE,w,a,q,L,dR]);rw[hOutEq,Ov]
end BoolStackDSL
end DSL
section Bridge
open Turing Function List
lemma dG(n a r:ℕ)(c:r<5)(i:ℕ)(d:i<=n):(bp n a r c i d).flatMap dQ=dd (r*(n+a)) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>simp[bp,dd,ih (by omega),QGate.code]
lemma dH(n a:ℕ):(br n a 4 le_rfl).flatMap dQ=dd (1*(n+a)) n++dd (2*(n+a)) n++dd (3*(n+a)) n++dd (4*(n+a)) n:=by simp[br,dG]
lemma dI{w W:ℕ}(c:ℕ)(d:c+w<=W)(g:e6 w):(bC c d g).code=de c g:=by
 cases g<;>rfl
lemma dJ(n a:ℕ)(c:E (e6 (n+a))):(bD n a c 5 le_rfl).flatMap dQ=c.flatMap (de (0*(n+a)))++c.flatMap (de (1*(n+a)))++c.flatMap (de (2*(n+a)))++c.flatMap (de (3*(n+a)))++c.flatMap (de (4*(n+a))):=by simp[bD,flatMap_map,dI]
lemma dK(n a:ℕ)(q:J (n+a))(c:E bS)(h):((bX n a q c h).map ew).flatMap dQ=dg (n+a) q.val c:=by
 induction c with
 | nil=>rfl
 | cons g c ih=>
  rcases g with ⟨j,k,d⟩
  have e:∀ mw:bR,(mw.toF n a q).val=df (n+a) q.val mw:=λ mw=>by cases mw<;>rfl
  simp[bX,dg,QGate.code,Nand.code,bS.toN,e,eW,ih]
lemma dL{n:ℕ}(C:e9 e6 n):dE C bT=(ck C).code dQ:=by
 have c:(ck C).gates.length=4*n+5*C.gates.length+30:=(by simp only[ck,dV,length_map,bt,bE,bZ,c4];rfl);rw[Program.code,c];simp only[dE,ck,bj,eW,dS,dH,dJ,bZ,dK,dR];rfl
lemma dM{k:ℕ}(P:cn k):∃ (s C:ℕ) (d:ea s),∀(n t:ℕ) (c:e7),(∃ S_end,P.v (au k n) S_end t/\(O (S_end (Fin.last k)))=c)->OutputsWithin d (Z n Y) c (C*(n+t+k+5)^2+C):=by let _:eb P.Q:=⟨P.start⟩;obtain ⟨s,C,d,e⟩:=bi P.prog;exact ⟨s,C,d,λ n t c ⟨S_end,hEv,hOut⟩=>e n t c ⟨P.done,S_end,hEv,P.hdone,hOut⟩⟩
lemma dN{F:∀ n,e9 e6 n}(hU:Uniform F (λ {w}=>dQ))(hP:PolySize F):Uniform (λ n=>ck (F n)) (λ {w}=>dQ):=by
 rcases hU with ⟨s,M,y,S,hM⟩;rcases hP with ⟨cP,dP,hSz⟩
 obtain ⟨s',e,M',h8⟩:=dM (dD M bT);let d:=max S dP+1;let k:=2*cP+50;let g:=30*y+1000*k^2+20;refine ⟨s',M',e*g^2+e+1,4*d,λ n=>?_⟩
 simp only[dW];obtain ⟨r,h9,L⟩:=dF M bT (F n) (by simpa[dW] using hM n);let z:=n+(F n).ancillas+(F n).gates.length+bT.length+10;let x:=30*(y*(n+1)^S)+1000*z^2;have hO:=h8 n x ((ck (F n)).code dQ) ⟨r,h9,by rw[show Fin.last 12=o from rfl,L,dL]⟩;have hSzn:=hSz n;let c:=(n+1)^d;have W:(n+1)^S<=c:=em (el n) (by omega);have h0:(n+1)^dP<=c:=em (el n) (by omega);have hBn:n+1<=c:=le_trans (by rw[pow_one]) (em (el n) (by omega));have R:1<=c:=Nat.one_le_pow d (n+1) (el n);have hA:z<=k*c:=by have:=ek cP h0;have h4:k*c=2*(cP*c)+50*c:=(by dsimp[k];rw[eg,Nat.mul_assoc]);have hL:bT.length=30:=rfl;dsimp[z];rw[hL,h4];omega
 have h5:z^2<=k^2*c^2:=(by rw[<- mul_pow];exact Nat.pow_le_pow_left hA 2);have h:c<=c^2:=(by rw[sq];exact Nat.le_mul_of_pos_left c (by omega));have hT:n+x+12+5<=g*c^2:=by
  have h2:30*(y*(n+1)^S)<=(30*y)*c^2:=(by rw[Nat.mul_assoc];exact ek 30 (ek y (le_trans W h)));have h3:1000*z^2<=(1000*k^2)*c^2:=(by rw[Nat.mul_assoc];exact ek 1000 h5);have hK:g*c^2=(30*y)*c^2+(1000*k^2)*c^2+20*c^2:=(by dsimp[g];simp only[eg]);dsimp[x];omega
 have h6:(n+x+12+5)^2<=g^2*(n+1)^(4*d):=by have h7:(c^2)^2=(n+1)^(4*d):=(by dsimp[c];rw[<- pow_mul,<- pow_mul];congr 1;omega);rw[<- h7,<- mul_pow];exact Nat.pow_le_pow_left hT 2
 have C:e*(n+x+12+5)^2+e<=(e*g^2+e+1)*(n+1)^(4*d):=by have h1:e*(n+x+12+5)^2<=(e*g^2)*(n+1)^(4*d):=(by rw[Nat.mul_assoc];exact ek e h6);have h2:e<=e*(n+1)^(4*d):=Nat.le_mul_of_pos_right e (Nat.one_le_pow _ _ (el n));have h3:(e*g^2+e+1)*(n+1)^(4*d)=(e*g^2)*(n+1)^(4*d)+e*(n+1)^(4*d)+(n+1)^(4*d):=(by simp only[eg,eh]);omega
 rcases hO with ⟨z',⟨⟨⟨j,he'⟩,hle'⟩⟩,hz'h,hz'r⟩
 exact ⟨z',⟨⟨⟨j,he'⟩,le_trans hle' C⟩⟩,hz'h,hz'r⟩
end Bridge
end PEqualBQP.Outside.L_child_260952f5066e5e0f77952b727d5823315a92c7666570a854dc9e7e44ac83af58
open PEqualBQP.UniformLanguages PEqualBQP.Outside.L_child_260952f5066e5e0f77952b727d5823315a92c7666570a854dc9e7e44ac83af58 in
theorem PEqualBQP.Outside.L_child_260952f5066e5e0f77952b727d5823315a92c7666570a854dc9e7e44ac83af58: ∀(x1:(x1:ℕ)->Program QGate x1), (Uniform x1 λ {x2:ℕ}=>QGate.code)-> PolySize x1-> (∀(x4:Word), acceptance x1 x4<=(1 / 3:ℝ)\/ (2 / 3:ℝ)<=acceptance x1 x4)-> ∃ (x5:(x5:ℕ)->Program QGate x5), (Uniform x5 λ {x6:ℕ}=>QGate.code)/\ PolySize x5/\ ∀(x6:Word), ((2 / 3:ℝ)<=acceptance x1 x6-> (3 / 4:ℝ)<=acceptance x5 x6)/\ (acceptance x1 x6<=(1 / 3:ℝ)-> acceptance x5 x6<=(1 / 4:ℝ)):=by
 intro F hU hP _
 refine ⟨λ n=>ck (F n),
 dN hU hP,
 cl hP,λ x=>?_⟩
 have hm:=acceptance_mem_unitInterval F x
 rw[cm]
 exact ⟨λ h=>ci h hm.2,
 λ h=>cj hm.1 h⟩
