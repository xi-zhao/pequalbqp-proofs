-- PBQP value 7
import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_deq_21
section ccz_bound
open PEqualBQP Complex Matrix
noncomputable section
private abbrev Z_:=ℤ
private abbrev R_:=ℝ
private abbrev C_:=ℂ
private abbrev N_:=ℕ
private abbrev B_:=Bool
private abbrev F8:=Fin 8
private abbrev F3:=Fin 3
private abbrev O3:=Op 3
private abbrev B3:=Bits 3
private abbrev I_:=Complex.I
private abbrev w_:=PEqualBQP.omega
private abbrev r2_:=Real.sqrt 2
private abbrev Isq:=Complex.I_sq
private abbrev mA:=@Matrix.mul_assoc
private abbrev mS:=@Matrix.mul_smul
private abbrev sM:=@Matrix.smul_mul
private abbrev mAd:=@Matrix.mul_add
private abbrev aM:=@Matrix.add_mul
private abbrev mO:=@Matrix.of_apply
private abbrev mD:=@Matrix.diagonal_apply
private abbrev m1:=@Matrix.one_apply
private abbrev mCT:=@Matrix.conjTranspose_apply
private abbrev mCM:=@Matrix.conjTranspose_mul
private abbrev mSA:=@Matrix.smul_apply
private abbrev mAA:=@Matrix.add_apply
private abbrev mMA:=@Matrix.mul_apply
private abbrev mNA:=@Matrix.neg_apply
private abbrev mSuA:=@Matrix.sub_apply
private abbrev mDi:=@Matrix.diagonal
private abbrev mDM:=@Matrix.diagonal_mul_diagonal
private abbrev mCA:=@Matrix.conjTranspose_add
private abbrev mCS:=@Matrix.conjTranspose_smul
private abbrev mC1:=@Matrix.conjTranspose_one
private abbrev mCC:=@Matrix.conjTranspose_conjTranspose
private abbrev mMP:=@Matrix.map_apply
private abbrev mNM:=@Matrix.neg_mul
private abbrev sC:=@Finset.sum_congr
private abbrev sA:=@Finset.sum_add_distrib
private abbrev mSu:=@Finset.mul_sum
private abbrev sE:=@Finset.sum_eq_single
private abbrev sU:=@Finset.mem_univ
private abbrev sI:=@Finset.sum_ite_eq'
private abbrev sP:=@Fintype.sum_prod_type
private abbrev iP:=@if_pos
private abbrev iN:=@if_neg
private abbrev lP:=@List.prod_cons
private abbrev cA:=@congrArg
private abbrev bFT:=Bool.false_eq_true
private abbrev bTF:=Bool.true_eq_false
private abbrev oM:=@one_mul
private abbrev mO1:=@mul_one
private abbrev oS:=@one_smul
private abbrev sS:=@smul_smul
private abbrev sE1:=@smul_eq_mul
private abbrev nML:=@Nat.mod_lt
private abbrev eSC:=@Equiv.sum_comp
private abbrev sRE:=starRingEnd
private abbrev iC0:=@Int.cast_zero
private abbrev iC1:=@Int.cast_one
private abbrev iCM:=@Int.cast_mul
private abbrev iCA:=@Int.cast_add
private abbrev iCN:=@Int.cast_neg
private abbrev iCS:=@Int.cast_sub
private abbrev iCO:=@Int.cast_ofNat
private abbrev iCC:=@Int.cast_natCast
private lemma aN:r2_^2=2:=Real.sq_sqrt (by norm_num)
private lemma dU:(0:R_) < r2_:=Real.sqrt_pos.mpr (by norm_num)
private lemma bo:r2_≠0:=ne_of_gt dU
private lemma eb:(r2_:C_)^2=2:=by exact_mod_cast aN
private lemma bm:(r2_:C_)*(r2_:C_)=2:=by rw[<- sq];exact eb
private lemma aO:(r2_:C_)≠0:=by exact_mod_cast bo
private lemma bK:(r2_:C_)*w_ = 1+I_:=by unfold w_ PEqualBQP.omega;rw[mul_div_cancel₀ _ aO]
private lemma c6:star w_ = (1-I_)/(r2_:C_):=by unfold w_ PEqualBQP.omega;simp[Complex.conj_ofReal,sub_eq_add_neg]
private lemma bB:(r2_:C_)*star w_ = 1-I_:=by rw[c6,mul_div_cancel₀ _ aO]
private lemma ab:w_*star w_ = 1:=by
 have a:((r2_:C_)*omega)*((r2_:C_)*star omega)=2:=by rw[bK,bB];ring_nf;simp[Isq];norm_num
 have b:((r2_:C_)*omega)*((r2_:C_)*star omega)=2*(w_*star omega):=by
   calc ((r2_:C_)*omega)*((r2_:C_)*star omega)
       = ((r2_:C_)*(r2_:C_))*(w_*star omega):=by ring
     _ = 2*(w_*star omega):=by rw[bm]
 rw[b] at a;exact mul_left_cancel₀ (by norm_num:(2:C_)≠0) (by simpa using a)
private lemma d9:w_+star w_ = (r2_:C_):=by apply mul_left_cancel₀ aO;rw[mul_add,bK,bB,bm];ring
private lemma d8:w_-star w_ = I_*(r2_:C_):=by
 apply mul_left_cancel₀ aO;rw[mul_sub,bK,bB]
 calc (1+I_)-(1-I_)=I_*2:=by ring
   _ = I_*((r2_:C_)*(r2_:C_)):=by rw[bm]
   _ = (r2_:C_)*(I_*(r2_:C_)):=by ring
private lemma ec:w_^2=I_:=by
 have a:=cA (fun z:C_=>z^2) bK;simp only[mul_pow,eb] at a
 have b:(1+I_)^2=2*I_:=by ring_nf;simp[Isq]
 rw[b] at a;exact mul_left_cancel₀ (by norm_num:(2:C_)≠0) a
private def N (x:F8):B3:=
 fun q=>if (x.val >>> q.val) &&& 1 == 1 then 1 else 0
private def W (x:B3):F8:=
 ⟨(x 0).val+2*(x 1).val+4*(x 2).val,by
   have c:=(x 0).isLt;have b:=(x 1).isLt;have a:=(x 2).isLt;omega⟩
private lemma dB (x:F8):W (N x)=x:=by fin_cases x<;>decide
private lemma O (x:B3):N (W x)=x:=by
 funext q;have i:=(x 0).isLt;have h:=(x 1).isLt;have g:=(x 2).isLt
 generalize c:x 0=a0
 generalize b:x 1=f
 generalize a:x 2=e
 have d:W x=⟨a0.val+2*f.val+4*e.val,by
     have:=a0.isLt;have:=f.isLt;have:=e.isLt;omega⟩:=by
   simp[W,c,b,a]
 rw[d];fin_cases q<;>fin_cases a0<;>fin_cases f<;>fin_cases e<;>
   simp[N,c,b,a]
private def eN:F8 ≃ B3 where
 toFun:=N
 invFun:=W
 left_inv:=dB
 right_inv:=O
private def n (x y:F8):F8:=
 ⟨(x.val^^^y.val) % 8,nML _ (by omega)⟩
private def D (x y:F8):B_:=
 let m:=x.val &&& y.val
 ((m &&& 1)+((m >>> 1) &&& 1)+((m >>> 2) &&& 1)) % 2 == 1
private def E (a b c d:F8):B_:=
 xor (D a d) (D b c)
private lemma cF:N 0=0:=by funext q;fin_cases q<;>decide
private lemma cG (x y:F8):N (n x y)=N x+N y:=by funext q;fin_cases x<;>fin_cases y<;>fin_cases q<;>decide
private lemma ep (x y:F8):PEqualBQP.dot (N x) (N y)=D x y:=by fin_cases x<;>fin_cases y<;>decide
private lemma bi (x y:F8):n x y=n y x:=by fin_cases x<;>fin_cases y<;>decide
private lemma d6 (x y z:F8):n (n x y) z=n x (n y z):=by fin_cases x<;>fin_cases y<;>fin_cases z<;>decide
private lemma aH (x:F8):n x x=0:=by fin_cases x<;>decide
private lemma aC (x:F8):n 0 x=x:=by fin_cases x<;>decide
private lemma aF (x:F8):n x 0=x:=by fin_cases x<;>decide
private lemma ay (x y:F8):n (n x y) y=x:=by rw[d6,aH,aF]
private lemma bc (x y:F8):n x (n x y)=y:=by rw[<- d6,aH,aC]
private lemma ca:∀ a b:F8,n a b=0↔a=b:=by decide
private lemma au:∀ a b c:F8,(c=n b c->b=0)/\(n a c=n b c->a=b)/\(c=n a (n b c)->a=b)/\(n a c=n a (n b c)->b=0):=by decide
private lemma ap (x y:F8):D x y=D y x:=by fin_cases x<;>fin_cases y<;>decide
private lemma aD (x y z:F8):D x (n y z)=xor (D x y) (D x z):=by fin_cases x<;>fin_cases y<;>fin_cases z<;>decide
private lemma bg (x y z:F8):D (n x y) z=xor (D x z) (D y z):=by rw[ap,aD,ap z x,ap z y]
private lemma a9 (x:F8):D 0 x=false:=by fin_cases x<;>decide
private lemma aJ (x:F8):D x 0=false:=by fin_cases x<;>decide
private def ag (q:F3):F8:=⟨(1 <<< q.val) % 8,nML _ (by omega)⟩
private lemma dl (q:F3):ag q≠0:=by fin_cases q<;>decide
private lemma bs (q:F3) (x:F8):(N x q=1)↔(D (ag q) x=true):=by revert q x;decide
private lemma cv (q:F3) (i j:F8):(∀ k:F3,k≠q->N i k=N j k)↔(i=j\/i=n j (ag q)):=by revert q i j;decide
private lemma bG (q:F3) (j:F8):N (n j (ag q)) q≠N j q:=by revert q j;decide
private lemma cz (a b c d:F8):E a b c d=E c d a b:=by simp only[E,ap a d,ap b c,Bool.xor_comm]
private lemma aV (a b f d e c:F8):E a b (n f e) (n d c)=xor (E a b f d) (E a b e c):=by
 simp only[E,aD]
 cases D a d<;>cases D a c<;>cases D b f<;>cases D b e<;>rfl
private lemma cy (a b:F8):E a b a b=false:=by simp[E,ap]
private lemma dP (c d:F8):E 0 0 c d=false:=by simp[E,a9]
private lemma aA (a b:F8):E a b 0 0=false:=by simp[E,aJ]
private def cn:Set (O3):=
 {M:O3 | ∃ (a b:B3) (s:B_),M=Matrix.of fun x y:B3=>
     if x=y+a then
       (if PEqualBQP.dot a b=true then I_ else 1)*
       if PEqualBQP.dot b y=s then 1 else -1
     else 0}
private def V (a b:F8) (s:B_):O3:=
 Matrix.of fun x y:B3=>
   if x=y+N a then
     (if PEqualBQP.dot (N a) (N b)=true then I_ else 1)*
     if PEqualBQP.dot (N b) y=s then 1 else -1
   else 0
private def ad (a b:F8):O3:=V a b false
private lemma b6 (a b:F8):V a b false=ad a b:=rfl
private lemma bu (a b:F8):V a b true=-ad a b:=by
 ext x y;simp only[ad,V,mO,mNA]
 by_cases c:x=y+N a
 · rw[iP c,iP c]
   cases PEqualBQP.dot (N b) y<;>simp
 · rw[iN c,iN c];simp
private lemma J (a b:F8) (s:B_):V a b s=(if s then (-1:C_) else 1)•ad a b:=by
 cases s
 · simp[b6]
 · simp[bu]
private lemma aj (a b:F8) (s:B_):V a b s ∈ cn:=
 ⟨N a,N b,s,rfl⟩
private lemma aI (M:O3):M ∈ cn↔∃ (a b:F8) (s:B_),M=V a b s:=by
 constructor
 · rintro ⟨a,b,s,rfl⟩
   refine ⟨W a,W b,s,?_⟩
   simp[V,O]
 · rintro ⟨a,b,s,rfl⟩;exact aj a b s
private lemma a5 (a b x y:F8):ad a b (N x) (N y)=if x=n y a then (if D a b=true then I_ else 1)*(if D b y=false then 1 else -1) else 0:=by simp only[ad,V,mO,<- cG,ep];have c:(N x=N (n y a))↔(x=n y a):=eN.injective.eq_iff;simp[c]
private lemma dw:ad 0 0=1:=by
 ext x y;rw[<- O x,<- O y,a5];simp only[aF,a9,bFT,↓reduceIte,oM,m1];have a:(N (W x)=N (W y))↔(W x=W y):=
   eN.injective.eq_iff
 simp[a]
private lemma be (a b:F8):(ad a b)ᴴ=ad a b:=by
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mCT,a5]
 have c:(j=n i a)↔(i=n j a):=by constructor<;>intro h<;>subst h<;>rw[ay]
 by_cases h:i=n j a
 · have d:j=n i a:=c.mpr h
   rw[iP d,iP h,h,aD,ap b a]
   cases D a b<;>cases D b j<;>simp
 · have d:¬ (j=n i a):=fun e=>h (c.mp e);rw[iN d,iN h];simp
private def bV (a b c d:F8):C_:=
 (if D a b then I_ else 1)*
 (if D c d then I_ else 1)*
 (if D (n a c) (n b d) then -I_ else 1)*
 (if D b c then -1 else 1)
private lemma cD (a b c d:F8):ad a b*ad c d=bV a b c d•ad (n a c) (n b d):=by
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mMA,mSA,sE1];rw[<- eSC eN];change ∑ k:F8,ad a b (N i) (N k)*ad c d (N k) (N j)=_;rw[sE (n j c)]
 · simp only[a5,bV,↓reduceIte]
   have g:n (n j c) a=n j (n a c):=by rw[d6,bi c a]
   rw[g]
   by_cases h:i=n j (n a c)
   · rw[iP h,iP h]
     have f:D b (n j c)=xor (D b j) (D b c):=aD b j c;have e:D (n b d) j=xor (D b j) (D d j):=bg b d j;rw[f,e]
     cases D a b<;>cases D c d<;>cases D (n a c) (n b d)<;>
       cases D b c<;>cases D b j<;>cases D d j<;>
       simp[Isq]<;>ring
   · rw[iN h,iN h];simp
 · intro k _ hk;rw[a5 c d k j,iN hk];simp
 · intro h;exact absurd (sU _) h
private lemma bJ (a b:F8):ad a b*ad a b=1:=by
 rw[cD,aH,aH,dw]
 have c:bV a b a b=1:=by
   simp only[bV,aH,a9,bFT,↓reduceIte,mO1,ap b a]
   cases D a b<;>simp[Isq]
 rw[c,oS]
private lemma aU (a b:F8) (s:B_):(V a b s)ᴴ=V a b s:=by
 cases s
 · exact be a b
 · rw[bu,Matrix.conjTranspose_neg,be]
private lemma bA (a b:F8) (s:B_):V a b s*V a b s=1:=by
 cases s
 · exact bJ a b
 · rw[bu,neg_mul_neg,bJ]
private def ae (a b c d:F8):Z_:=
 (if D a b=false && D c d=false then -1 else 1)*
 (if D b c=true then -1 else 1)
private lemma aP (a b c d:F8):(ae a b c d:R_)=1\/(ae a b c d:R_)=-1:=by
 unfold ae
 cases D a b<;>cases D c d<;>cases D b c<;>simp
private lemma dK (a b c d:F8) (h:E a b c d=true):ae a b (n a c) (n b d)=-ae a b c d:=by
 have e:∀ a b c d:F8,E a b c d=true->ae a b (n a c) (n b d)=-ae a b c d:=by decide
 exact e a b c d h
private lemma e3 (a b c d:F8):D (n a c) (n b d)=xor (xor (D a b) (D c d)) (E a b c d):=by
 simp only[bg,aD,E,ap c b]
 cases D a b<;>cases D a d<;>cases D b c<;>cases D c d<;>rfl
private lemma aG {a b c d:F8} (h:E a b c d=false):ad a b*ad c d=ad c d*ad a b:=by
 rw[cD,cD,bi c a,bi d b];congr 1;simp only[bV,ap d a,bi c a,bi d b]
 have e:D b c=D a d:=by
   simp only[E] at h
   cases g:D a d<;>cases f:D b c<;>simp_all
 rw[e]
 cases D a b<;>cases D c d<;>cases D (n a c) (n b d)<;>
   cases D a d<;>simp<;>ring
private lemma az {a b c d:F8} (h:E a b c d=true):ad a b*ad c d=-(ad c d*ad a b):=by
 rw[cD,cD,bi c a,bi d b,<- neg_smul];congr 1;simp only[bV,ap d a,bi c a,bi d b]
 have e:D b c=!(D a d):=by
   simp only[E] at h
   cases g:D a d<;>cases f:D b c<;>simp_all
 rw[e]
 cases D a b<;>cases D c d<;>cases D (n a c) (n b d)<;>
   cases D a d<;>simp<;>ring
private lemma bL {a b c d:F8} (h:E a b c d=true):(-I_)•(ad a b*ad c d)=(ae a b c d:C_)•ad (n a c) (n b d):=by
 rw[cD,sS];congr 1;simp only[bV,ae,e3,h]
 cases D a b<;>cases D c d<;>cases D b c<;>simp[Isq]
private lemma d4 {a b c d:F8} (h:E a b c d=true):I_•(ad a b*ad c d)=(-(ae a b c d:C_))•ad (n a c) (n b d):=by have f:=bL h;have e:=cA (fun M:O3=>(-1:C_)•M) f;simp only[sS,neg_mul,oM,neg_neg] at e;simpa using e
private def b8 (M:O3):C_:=
 (∑ x:F8,M (N x) (N x))/8
private lemma eP (A B:O3):b8 (A-B)=b8 A-b8 B:=by simp only[b8,mSuA,Finset.sum_sub_distrib,sub_div]
private lemma b0 (c:C_) (A:O3):b8 (c•A)=c*b8 A:=by simp only[b8,mSA,sE1,<- mSu,mul_div_assoc]
private lemma bO (A B:O3):b8 (A*B)=b8 (B*A):=by
 simp only[b8,mMA];congr 1
 calc ∑ x:F8,∑ y:B3,A (N x) y*B y (N x)
     = ∑ x:F8,∑ y:F8,A (N x) (N y)*B (N y) (N x):=by refine sC rfl fun x _=>(eSC eN _).symm
   _ = ∑ y:F8,∑ x:F8,B (N y) (N x)*A (N x) (N y):=by
         rw[Finset.sum_comm]
         refine sC rfl fun y _=>sC rfl fun x _=>mul_comm _ _
   _ = ∑ y:F8,∑ x:B3,B (N y) x*A x (N y):=by refine sC rfl fun y _=>eSC eN (fun x=>B (N y) x*A x (N y))
private lemma dx (A:O3):b8 Aᴴ=star (b8 A):=by simp only[b8,mCT,star_div₀,star_sum,star_ofNat]
private lemma cj (v:F8):(∑ x:F8,if D v x=false then (1:C_) else -1)=if v=0 then 8 else 0:=by
 have a:∀ u:F8,((([0,1,2,3,4,5,6,7]:List (F8)).map (fun x=>if D u x=false then (1:Z_) else -1)).sum)=if u=0 then 8 else 0:=by decide
 have b:(∑ x:F8,if D v x=false then (1:C_) else -1)=(((([0,1,2,3,4,5,6,7]:List (F8)).map (fun x=>if D v x=false then (1:Z_) else -1)).sum:Z_):C_):=by simp[Fin.sum_univ_eight,add_assoc]
 rw[b,a v];split_ifs<;>norm_num
private lemma eR (a b:F8):b8 (ad a b)=if a=0/\b=0 then 1 else 0:=by
 simp only[b8,a5]
 by_cases d:a=0
 · subst d;simp only[aF,↓reduceIte,a9,bFT,oM,true_and];rw[cj b];split_ifs<;>norm_num
 · have c:∀ x:F8,x≠n x a:=by
     intro x hx;have:n x x=n x (n x a):=cA (n x) hx;rw[aH,bc] at this;exact d this.symm
   simp[d,c]
private lemma bk (a b c d:F8):b8 (ad a b*ad c d)=if a=c/\b=d then 1 else 0:=by
 rw[cD,b0,eR]
 have f:n a c=0↔a=c:=by
   constructor
   · intro h
     have:=cA (fun z=>n z c) h;rw[ay,aC] at this;exact this
   · intro h;subst h;exact aH a
 have e:n b d=0↔b=d:=by
   constructor
   · intro h
     have:=cA (fun z=>n z d) h;rw[ay,aC] at this;exact this
   · intro h;subst h;exact aH b
 by_cases h:a=c/\b=d
 · rcases h with ⟨rfl,rfl⟩
   have g:bV a b a b=1:=by
     simp only[bV,aH,a9,bFT,↓reduceIte,mO1,ap b a]
     cases D a b<;>simp[Isq]
   simp[aH,g]
 · have k:¬ (n a c=0/\n b d=0):=by
     rintro ⟨j,i⟩;exact h ⟨f.mp j,e.mp i⟩
   simp[h,k]
private lemma co {a b c d:F8} {s t:B_} (h:V a b s=V c d t):a=c/\b=d:=by
 by_contra e;have f:=cA (fun M:O3=>b8 (ad a b*M)) h;rw[J,J,mS,mS,b0,b0,bk,bk] at f;simp only[and_self,↓reduceIte,mO1,e,mul_zero] at f
 cases s<;>norm_num at f
private def aL (P:O3):O3:=
 (((1:C_)+omega)/2)•(1:O3)+(((1:C_)-omega)/2)•P
private def o (a b:F8) (s:B_):O3:=aL (V a b s)
private def bN (P:O3):O3:=
 (((1:C_)+I_)/2)•(1:O3)+(((1:C_)-I_)/2)•P
private lemma bD {P:O3} (e:P*P=1) (a b c d:C_):(a•(1:O3)+b•P)*(c•(1:O3)+d•P)=(a*c+b*d)•(1:O3)+(a*d+b*c)•P:=by simp only[aM,mAd,sM,mS,oM,mO1,e,smul_add,sS,add_smul,mul_comm c a,mul_comm c b,mul_comm d a,mul_comm d b];abel
private lemma aR {P:O3} (a:Pᴴ=P):(aL P)ᴴ=(((1:C_)+star omega)/2)•(1:O3)+(((1:C_)-star omega)/2)•P:=by simp only[aL,mCA,mCS,mC1,a,star_div₀,star_add,star_sub,star_one,star_ofNat]
private lemma cH {P:O3} (g:Pᴴ=P) (a:P*P=1):aL P*(aL P)ᴴ=1/\(aL P)ᴴ*aL P=1:=by
 have e:((1:C_)+omega)/2*((1+star omega)/2)+((1-omega)/2)*((1-star omega)/2)=1:=by
   have f:=ab
   calc ((1:C_)+omega)/2*((1+star omega)/2)+
         ((1-omega)/2)*((1-star omega)/2)
       = (2+2*(w_*star omega))/4:=by ring
     _ = 1:=by rw[f];norm_num
 have c:((1:C_)+omega)/2*((1-star omega)/2)+((1-omega)/2)*((1+star omega)/2)=0:=by
   have f:=ab
   calc ((1:C_)+omega)/2*((1-star omega)/2)+
         ((1-omega)/2)*((1+star omega)/2)
       = (2-2*(w_*star omega))/4:=by ring
     _ = 0:=by rw[f];norm_num
 constructor
 · rw[aR g,aL,bD a,e,c];simp
 · rw[aR g,aL,bD a]
   have d:((1+star omega)/2)*((1+omega)/2)+((1-star omega)/2)*((1-omega)/2)=1:=
     calc ((1+star omega)/2)*((1+omega)/2)+
           ((1-star omega)/2)*((1-omega)/2)
         = ((1:C_)+omega)/2*((1+star omega)/2)+((1-omega)/2)*((1-star omega)/2):=by ring
       _ = 1:=e
   have b:((1+star omega)/2)*((1-omega)/2)+((1-star omega)/2)*((1+omega)/2)=0:=
     calc ((1+star omega)/2)*((1-omega)/2)+
           ((1-star omega)/2)*((1+omega)/2)
         = ((1:C_)+omega)/2*((1-star omega)/2)+((1-omega)/2)*((1+star omega)/2):=by ring
       _ = 0:=c
   rw[d,b];simp
private lemma aY {P:O3} (b:Pᴴ=P):(aL P)ᴴ=(star omega)•aL (-P):=by
 rw[aR b,aL];simp only[smul_add,sS,smul_neg]
 have d:star w_*((1+omega)/2)=(1+star omega)/2:=by
   have a:star w_*w_ = 1:=by rw[mul_comm];exact ab
   calc star w_*((1+omega)/2)=(star w_+star w_*omega)/2:=by ring
     _ = (1+star omega)/2:=by rw[a];ring
 have c:-(star w_*((1-omega)/2))=(1-star omega)/2:=by
   have a:star w_*w_ = 1:=by rw[mul_comm];exact ab
   calc -(star w_*((1-omega)/2))=(star w_*w_-star omega)/2:=by ring
     _ = (1-star omega)/2:=by rw[a]
 rw[d,<- neg_smul,c]
private lemma du (a b:F8) (s:B_):(o a b s)ᴴ=(star omega)•o a b (!s):=by
 unfold o;rw[aY (aU a b s)];congr 2
 cases s<;>simp[b6,bu]
private lemma eQ {P:O3} (a:P*P=1):aL P*aL P=bN P:=by
 rw[aL,bN,bD a]
 have c:((1+omega)/2)*((1+omega)/2)+((1-omega)/2)*((1-omega)/2)=(1+I_)/2:=by
   calc ((1+omega)/2)*((1+omega)/2)+((1-omega)/2)*((1-omega)/2)
       = (1+w_^2)/2:=by ring
     _ = (1+I_)/2:=by rw[ec]
 have b:((1+omega)/2)*((1-omega)/2)+((1-omega)/2)*((1+omega)/2)=(1-I_)/2:=by
   calc ((1+omega)/2)*((1-omega)/2)+((1-omega)/2)*((1+omega)/2)
       = (1-w_^2)/2:=by ring
     _ = (1-I_)/2:=by rw[ec]
 rw[c,b]
private lemma c8 (a b:F8) (c e:B_):o a b c*o a b e=if c=e then bN (V a b c) else w_•(1:O3):=by
 by_cases h:c=e
 · subst h;rw[iP rfl];exact eQ (bA a b c)
 · rw[iN h]
   have i:e=!c:=by cases c<;>cases e<;>simp_all
   subst i
   have f:V a b (!c)=-V a b c:=by cases c<;>simp[b6,bu]
   unfold o;rw[f];have d:=(cH (aU a b c) (bA a b c)).1;have g:=aY (aU a b c);have j:w_*star w_ = 1:=ab
   calc aL (V a b c)*aL (-V a b c)
       = w_•(aL (V a b c)*((star omega)•aL (-V a b c))):=by rw[mS,sS,j,oS]
     _ = w_•(aL (V a b c)*(aL (V a b c))ᴴ):=by rw[<- g]
     _ = w_•1:=by rw[d]
private lemma el {P:O3} (g:Pᴴ=P) (a:P*P=1):bN P*(bN P)ᴴ=1/\(bN P)ᴴ*bN P=1:=by
 have f:(bN P)ᴴ=(((1:C_)-I_)/2)•(1:O3)+(((1:C_)+I_)/2)•P:=by simp only[bN,mCA,mCS,mC1,g,star_div₀,star_add,star_sub,star_one,star_ofNat,Complex.star_def,Complex.conj_I];simp[sub_eq_add_neg]
 have e:((1:C_)+I_)/2*((1-I_)/2)+((1-I_)/2)*((1+I_)/2)=1:=by ring_nf;simp[Isq];norm_num
 have c:((1:C_)+I_)/2*((1+I_)/2)+((1-I_)/2)*((1-I_)/2)=0:=by ring_nf;simp[Isq]
 constructor
 · rw[f,bN,bD a,e,c];simp
 · rw[f,bN,bD a]
   have d:((1-I_)/2)*((1+I_)/2)+((1+I_)/2)*((1-I_)/2)=1:=
     calc ((1-I_)/2)*((1+I_)/2)+
           ((1+I_)/2)*((1-I_)/2)
         = ((1:C_)+I_)/2*((1-I_)/2)+((1-I_)/2)*((1+I_)/2):=by ring
       _ = 1:=e
   have b:((1-I_)/2)*((1-I_)/2)+((1+I_)/2)*((1+I_)/2)=0:=
     calc ((1-I_)/2)*((1-I_)/2)+
           ((1+I_)/2)*((1+I_)/2)
         = ((1:C_)+I_)/2*((1+I_)/2)+((1-I_)/2)*((1-I_)/2):=by ring
       _ = 0:=c
   rw[d,b];simp
private lemma cJ (a b:F8) (s:B_):∀ Q ∈ cn,∃ Q' ∈ cn,bN (V a b s)*Q=Q'*bN (V a b s):=by
 intro Q hQ;rcases (aI Q).mp hQ with ⟨c,d,t,rfl⟩
 by_cases j:E a b c d=false
 · refine ⟨V c d t,aj c d t,?_⟩
   have g:V a b s*V c d t=V c d t*V a b s:=by rw[J,J,sM,mS,sM,mS,aG j,smul_comm]
   simp only[bN,aM,mAd,sM,mS,oM,mO1,g]
 · have e:E a b c d=true:=by cases h:E a b c d<;>simp_all
   have i:V a b s*V c d t=-(V c d t*V a b s):=by rw[J,J,sM,mS,sM,mS,az e,smul_neg,smul_neg,smul_comm]
   let sg:B_:=xor (xor s t) (decide (ae a b c d=-1))
   refine ⟨V (n a c) (n b d) sg,aj _ _ _,?_⟩
   have q:(-I_)•(V a b s*V c d t)=V (n a c) (n b d) sg:=by
     rw[J a b s,J c d t,sM,mS,smul_comm (-I_),smul_comm (-I_),bL e,sS,sS,J];congr 1;simp only[sg];rcases aP a b c d with l | l
     · have f:ae a b c d=1:=by exact_mod_cast l
       simp only[f];cases s<;>cases t<;>simp
     · have f:ae a b c d=-1:=by exact_mod_cast l
       simp only[f];cases s<;>cases t<;>simp
   rw[<- q];have k:V a b s*V a b s=1:=bA a b s;simp only[bN,aM,mAd,sM,mS,oM,mO1,sS]
   have r:(V a b s*V c d t)*V a b s=-V c d t:=by rw[i,mNM,mA,k,mO1]
   rw[r,smul_neg]
   have p:((1+I_)/2)*(-I_)=(1-I_)/2:=by ring_nf;simp[Isq];ring
   have m:-(((1-I_)/2)*(-I_))=(1+I_)/2:=by ring_nf;simp[Isq];ring
   rw[p,<- neg_smul,m,add_comm]
private lemma eg (a b:F8) (s:B_) (d c:F8):(o a b s)ᴴ*ad d c*o a b s=if E a b d c=false then ad d c else (1/(r2_:C_))•(ad d c-(((if s then (-1:Z_) else 1)*ae a b d c:Z_):C_)•ad (n a d) (n b c)):=by
 by_cases f:E a b d c=false
 · rw[iP f]
   have j:V a b s*ad d c=ad d c*V a b s:=by rw[J,sM,mS,aG f]
   have g:ad d c*o a b s=o a b s*ad d c:=by simp only[o,aL,mAd,aM,mS,sM,mO1,oM,j]
   rw[mA,g,<- mA];unfold o;rw[(cH (aU a b s) (bA a b s)).2,oM]
 · have e:E a b d c=true:=by cases h:E a b d c<;>simp_all
   rw[iN f]
   have k:ad d c*V a b s=-(V a b s*ad d c):=by
     have m:ad d c*ad a b=-(ad a b*ad d c):=
       az (by rw[cz];exact e)
     rw[J,mS,sM,m,smul_neg]
   have i:ad d c*o a b s=((((1:C_)+omega)/2)•(1:O3)+(-(((1:C_)-omega)/2))•V a b s)*ad d c:=by simp only[o,aL,mAd,aM,mS,sM,mO1,oM,k,smul_neg,neg_smul,mNM]
   rw[mA,i,<- mA,o,aR (aU a b s)];have l:V a b s*V a b s=1:=bA a b s
   have u:(((1:C_)+star omega)/2)*(((1:C_)+omega)/2)+(((1:C_)-star omega)/2)*(-(((1:C_)-omega)/2))=1/(r2_:C_):=by
     have q:=d9
     calc (((1:C_)+star omega)/2)*(((1:C_)+omega)/2)+
           (((1:C_)-star omega)/2)*(-(((1:C_)-omega)/2))
         = (w_+star omega)/2:=by ring
       _ = (r2_:C_)/2:=by rw[q]
       _ = 1/(r2_:C_):=by rw[div_eq_div_iff (by norm_num) aO,oM,bm]
   have t:(((1:C_)+star omega)/2)*(-(((1:C_)-omega)/2))+(((1:C_)-star omega)/2)*(((1:C_)+omega)/2)=I_/(r2_:C_):=by
     have p:=d8
     calc (((1:C_)+star omega)/2)*(-(((1:C_)-omega)/2))+
           (((1:C_)-star omega)/2)*(((1:C_)+omega)/2)
         = (w_-star omega)/2:=by ring
       _ = I_*(r2_:C_)/2:=by rw[p]
       _ = I_/(r2_:C_):=by rw[div_eq_div_iff (by norm_num) aO,mul_assoc,bm,mul_comm]
   rw[bD l,u,t,aM,sM,sM,oM,J,sM,sS]
   have r:(I_/(r2_:C_))*(if s then (-1:C_) else 1)=((1/(r2_:C_))*(if s then (-1:C_) else 1))*I_:=by ring
   rw[r,<- sS,d4 e,sS,smul_sub,sS];rw[sub_eq_add_neg,<- neg_smul];congr 2
   cases s<;>simp<;>ring
private abbrev Y:=F8×F8
private def a8 (U:O3) (p q:Y):R_:=
 (b8 (ad p.1 p.2*U*ad q.1 q.2*Uᴴ)).re
private lemma av (U:O3) (p q:Y):(a8 U p q:C_)=b8 (ad p.1 p.2*U*ad q.1 q.2*Uᴴ):=by
 unfold a8;apply Complex.ext
 · simp
 · simp only[Complex.ofReal_im]
   have a:star (b8 (ad p.1 p.2*U*ad q.1 q.2*Uᴴ))=b8 (ad p.1 p.2*U*ad q.1 q.2*Uᴴ):=by
     rw[<- dx];simp only[mCM,mCC,be]
     have c:U*(ad q.1 q.2*(Uᴴ*ad p.1 p.2))=(U*ad q.1 q.2*Uᴴ)*ad p.1 p.2:=by simp only[mA]
     rw[c,bO];simp only[mA]
   have b:=cA Complex.im a;simp only[Complex.star_def,Complex.conj_im] at b;linarith
private lemma eM (α:C_) (hα:α*star α=1) (U:O3) (p q:Y):a8 (α•U) p q=a8 U p q:=by
 have h:(a8 (α•U) p q:C_)=(a8 U p q:C_):=by rw[av,av];simp only[mCS,mS,sM,b0,<- mul_assoc];rw[mul_comm (star α) α,hα,oM]
 exact_mod_cast h
private lemma cE (p q:Y):a8 1 p q=if p=q then 1 else 0:=by
 rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
 by_cases e:(a,b)=(c,d)
 · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
   rw[iP rfl]
   have h:(a8 1 (a,b) (a,b):C_)=1:=by rw[av,mC1,mO1,mO1,bk];simp
   exact_mod_cast h
 · rw[iN e]
   have f:¬ (a=c/\b=d):=fun ⟨i,g⟩=>e (by subst i;subst g;rfl)
   have h:(a8 1 (a,b) (c,d):C_)=0:=by rw[av,mC1,mO1,mO1,bk,iN f]
   exact_mod_cast h
private lemma b7 (a b:F8) (s:B_) (U:O3) (p q:Y):a8 (o a b s*U) p q=if E a b p.1 p.2=false then a8 U p q else (a8 U p q-(((if s then (-1:Z_) else 1)*ae a b p.1 p.2:Z_):R_)*a8 U (n a p.1,n b p.2) q)/r2_:=by
 have e:(a8 (o a b s*U) p q:C_)=b8 (((o a b s)ᴴ*ad p.1 p.2*o a b s)*(U*ad q.1 q.2*Uᴴ)):=by
   rw[av,mCM]
   have i:ad p.1 p.2*(o a b s*U)*ad q.1 q.2*(Uᴴ*(o a b s)ᴴ)=(ad p.1 p.2*o a b s*(U*ad q.1 q.2*Uᴴ))*(o a b s)ᴴ:=by simp only[mA]
   rw[i,bO];simp only[mA]
 rw[eg] at e
 by_cases c:E a b p.1 p.2=false
 · rw[iP c] at e ⊢
   have h:(a8 (o a b s*U) p q:C_)=(a8 U p q:C_):=by rw[e,av];simp only[mA]
   exact_mod_cast h
 · rw[iN c] at e ⊢
   rw[sM,Matrix.sub_mul,sM,b0,eP,b0] at e
   have g:b8 (ad p.1 p.2*(U*ad q.1 q.2*Uᴴ))=(a8 U p q:C_):=by rw[av];simp only[mA]
   have f:b8 (ad (n a p.1) (n b p.2)*(U*ad q.1 q.2*Uᴴ))=(a8 U (n a p.1,n b p.2) q:C_):=by rw[av];simp only[mA]
   rw[g,f] at e
   have d:(a8 (o a b s*U) p q:C_)=(((a8 U p q-(((if s then (-1:Z_) else 1)*ae a b p.1 p.2:Z_):R_)*a8 U (n a p.1,n b p.2) q)/r2_:R_):C_):=by rw[e];cases s<;>simp<;>ring
   exact_mod_cast d
private def a7 (U:O3) (p:Y):R_:=
 ∑ q:Y,if q=(0,0) then 0 else (a8 U p q)^4
private def bM (U:O3):R_:=
 ∑ p:Y,if p=(0,0) then 0 else a7 U p
private lemma dI (U:O3) (p:Y):0<=a7 U p:=by
 apply Finset.sum_nonneg;intro q _;split_ifs
 · exact le_refl 0
 · positivity
private lemma c3 (α:C_) (hα:α*star α=1) (U:O3):bM (α•U)=bM U:=by simp only[bM,a7,eM α hα]
private def ax (C:O3):Prop:=
 C*Cᴴ=1/\Cᴴ*C=1/\∀ P ∈ cn,∃ Q ∈ cn,C*P=Q*C
private lemma bp (a b:F8) (s:B_):ax (bN (V a b s)):=by have c:=el (aU a b s) (bA a b s);exact ⟨c.1,c.2,cJ a b s⟩
private lemma cO {K:O3} (c:ax K) (p:Y) (f:p≠(0,0)) (s:B_):∃ (p':Y) (s':B_),p'≠(0,0)/\K*o p.1 p.2 s*Kᴴ=o p'.1 p'.2 s':=by
 rcases c.2.2 (V p.1 p.2 s) (aj p.1 p.2 s) with ⟨Q,i,e⟩;rcases (aI Q).mp i with ⟨a',b',s',rfl⟩
 have a:K*V p.1 p.2 s*Kᴴ=V a' b' s':=by rw[e,mA,c.1,mO1]
 have d:(a',b')≠(0,0):=by
   intro k;rcases Prod.mk.inj k with ⟨rfl,rfl⟩
   have b:V p.1 p.2 s=V 0 0 s':=by
     have j:Kᴴ*(K*V p.1 p.2 s*Kᴴ)*K=V p.1 p.2 s:=by simp only[mA,c.2.1,mO1,<- mA Kᴴ K,oM]
     rw[<- j,a,J,dw,mS,sM,mO1,c.2.1]
   rcases co b with ⟨h,g⟩;exact f (Prod.ext h g)
 refine ⟨(a',b'),s',d,?_⟩
 rw[o,o,aL,aL,mAd,aM,mS,mS,sM,sM,mO1,c.1,a]
private def aa (L:List (Y×B_)):O3:=
 (L.map (fun x=>o x.1.1 x.1.2 x.2)).prod
private lemma bE {C1 C2:O3} (l:ax C1) (k:ax C2):ax (C1*C2):=by
 rcases l with ⟨f,h,g⟩;rcases k with ⟨c,e,d⟩
 refine ⟨?_,?_,?_⟩
 · rw[mCM,mA,<- mA C2,c,oM,f]
 · rw[mCM,mA,<- mA C1ᴴ,h,oM,e]
 · intro P hP;rcases d P hP with ⟨Q,j,b⟩;rcases g Q j with ⟨R,i,a⟩;exact ⟨R,i,by rw[mA,b,<- mA,a,mA]⟩
private lemma aS {C:O3} (I:ax C):ax Cᴴ:=by
 rcases I with ⟨t,f,v⟩
 refine ⟨by rw[mCC];exact f,
         by rw[mCC];exact t,?_⟩
 have m:∀ p:Y,∃ (q:Y) (s:B_),C*ad p.1 p.2*Cᴴ=V q.1 q.2 s:=by intro p;rcases v (ad p.1 p.2) (aj p.1 p.2 false) with ⟨Q,G,u⟩;rcases (aI Q).mp G with ⟨a,b,s,rfl⟩;exact ⟨(a,b),s,by rw[u,mA,t,mO1]⟩
 choose φ σ hφ using m
 have r:Function.Injective φ:=by
   intro d c heq;have y:=hφ d;have K:=hφ c;rw[heq] at y
   have e:b8 (ad d.1 d.2*ad c.1 c.2)=b8 ((C*ad d.1 d.2*Cᴴ)*(C*ad c.1 c.2*Cᴴ)):=by
     have A:(C*ad d.1 d.2*Cᴴ)*(C*ad c.1 c.2*Cᴴ)=(C*(ad d.1 d.2*ad c.1 c.2))*Cᴴ:=by simp only[mA];rw[<- mA Cᴴ C,f,oM]
     rw[A,bO (C*_) Cᴴ,<- mA,f,oM]
   rw[y,K,J,J,sM,mS,b0,b0,bk,bk] at e;simp only[and_self,↓reduceIte,mO1] at e
   by_contra hne
   have l:¬ (d.1=c.1/\d.2=c.2):=by rintro ⟨F,B⟩;exact hne (Prod.ext F B)
   rw[iN l] at e
   cases x:σ d<;>cases w:σ c<;>simp[x,w] at e
 have i:Function.Surjective φ:=Finite.injective_iff_surjective.mp r;intro P hP;rcases (aI P).mp hP with ⟨a,b,s,rfl⟩;rcases i (a,b) with ⟨p,z⟩;have g:=hφ p;rw[z] at g
 have j:Cᴴ*V a b (σ p)=ad p.1 p.2*Cᴴ:=by rw[<- g];simp only[<- mA,f,oM]
 refine ⟨V p.1 p.2 (xor s (σ p)),aj p.1 p.2 _,?_⟩
 have k:V a b s=(if xor s (σ p) then (-1:C_) else 1)•V a b (σ p):=by rw[J,J,sS];congr 1;cases s<;>cases σ p<;>simp
 rw[k,mS,j,J,sM]
private lemma cw {C:O3} (I:ax C):∃ (e:Y ≃ Y) (σ:Y->B_),e (0,0)=(0,0)/\∀ p:Y,C*ad p.1 p.2*Cᴴ=(if σ p then (-1:C_) else 1)•ad (e p).1 (e p).2:=by
 rcases I with ⟨l,m,u⟩
 have j:∀ p:Y,∃ (q:Y) (s:B_),C*ad p.1 p.2*Cᴴ=V q.1 q.2 s:=by intro p;rcases u (ad p.1 p.2) (aj p.1 p.2 false) with ⟨Q,G,t⟩;rcases (aI Q).mp G with ⟨a,b,s,rfl⟩;exact ⟨(a,b),s,by rw[t,mA,l,mO1]⟩
 choose φ σ hφ using j
 have g:Function.Injective φ:=by
   intro d c heq;have r:=hφ d;have w:=hφ c;rw[heq] at r
   have f:b8 (ad d.1 d.2*ad c.1 c.2)=b8 ((C*ad d.1 d.2*Cᴴ)*(C*ad c.1 c.2*Cᴴ)):=by
     have A:(C*ad d.1 d.2*Cᴴ)*(C*ad c.1 c.2*Cᴴ)=(C*(ad d.1 d.2*ad c.1 c.2))*Cᴴ:=by simp only[mA];rw[<- mA Cᴴ C,m,oM]
     rw[A,bO (C*_) Cᴴ,<- mA,m,oM]
   rw[r,w,J,J,sM,mS,b0,b0,bk,bk] at f;simp only[and_self,↓reduceIte,mO1] at f
   by_contra hne
   have i:¬ (d.1=c.1/\d.2=c.2):=by rintro ⟨F,B⟩;exact hne (Prod.ext F B)
   rw[iN i] at f
   cases x:σ d<;>cases v:σ c<;>simp[x,v] at f
 have k:Function.Bijective φ:=⟨g,Finite.injective_iff_surjective.mp g⟩
 refine ⟨Equiv.ofBijective φ k,σ,?_,?_⟩
 · have z:=hφ (0,0)
   simp only[dw,mO1,l] at z
   have y:V 0 0 false=V (φ (0,0)).1 (φ (0,0)).2 (σ (0,0)):=by rw[b6,dw];exact z
   rcases co y with ⟨r,w⟩;exact Prod.ext r.symm w.symm
 · intro p;simpa [Equiv.ofBijective_apply,J] using hφ p
private lemma dV (U C:O3) (i:ax C) (p:Y):a7 (U*C) p=a7 U p:=by
 rcases cw i with ⟨e,σ,g,h⟩;unfold a7;rw[<- eSC e.symm]
 refine sC rfl fun q _=>?_
 have a:(e.symm q=(0,0))↔(q=(0,0)):=by rw[Equiv.symm_apply_eq,g]
 by_cases f:q=(0,0)
 · rw[iP (a.mpr f),iP f]
 · rw[iN (mt a.mp f),iN f]
   have c:a8 (U*C) p (e.symm q)=(if σ (e.symm q) then (-1:R_) else 1)*a8 U p q:=by
     have d:(a8 (U*C) p (e.symm q):C_)=((if σ (e.symm q) then (-1:R_) else 1)*a8 U p q:R_):=by
       rw[av,mCM]
       have b:ad p.1 p.2*(U*C)*ad (e.symm q).1 (e.symm q).2*(Cᴴ*Uᴴ)=ad p.1 p.2*U*(C*ad (e.symm q).1 (e.symm q).2*Cᴴ)*Uᴴ:=by simp only[mA]
       rw[b,h (e.symm q),Equiv.apply_symm_apply];simp only[mS,sM,b0,<- av]
       cases σ (e.symm q)<;>simp
     exact_mod_cast d
   rw[c,mul_pow]
   cases σ (e.symm q)<;>norm_num
private lemma cT (U C:O3) (a:ax C):bM (U*C)=bM U:=by
 unfold bM
 refine sC rfl fun p _=>?_
 split_ifs
 · rfl
 · exact dV U C a p
private lemma cr (G U:O3) (j:ax G):bM (G*U)=bM U:=by
 rcases cw (aS j) with ⟨e,σ,h,i⟩;unfold bM;rw[<- eSC e.symm]
 refine sC rfl fun p _=>?_
 have a:(e.symm p=(0,0))↔(p=(0,0)):=by rw[Equiv.symm_apply_eq,h]
 by_cases g:p=(0,0)
 · rw[iP (a.mpr g),iP g]
 · rw[iN (mt a.mp g),iN g]
   unfold a7
   refine sC rfl fun q _=>?_
   split_ifs with k
   · rfl
   · have d:a8 (G*U) (e.symm p) q=(if σ (e.symm p) then (-1:R_) else 1)*a8 U p q:=by
       have f:(a8 (G*U) (e.symm p) q:C_)=((if σ (e.symm p) then (-1:R_) else 1)*a8 U p q:R_):=by
         rw[av,mCM]
         have c:ad (e.symm p).1 (e.symm p).2*(G*U)*ad q.1 q.2*(Uᴴ*Gᴴ)=(ad (e.symm p).1 (e.symm p).2*G*(U*ad q.1 q.2*Uᴴ))*Gᴴ:=by simp only[mA]
         rw[c,bO]
         have b:Gᴴ*(ad (e.symm p).1 (e.symm p).2*G*(U*ad q.1 q.2*Uᴴ))=(Gᴴ*ad (e.symm p).1 (e.symm p).2*Gᴴᴴ)*(U*ad q.1 q.2*Uᴴ):=by simp only[mCC,mA]
         rw[b,i (e.symm p),Equiv.apply_symm_apply];simp only[sM,b0,<- mA,<- av]
         cases σ (e.symm p)<;>simp
       exact_mod_cast f
     rw[d,mul_pow]
     cases σ (e.symm p)<;>norm_num
private lemma cS (a b:F8):(ad a b).map (sRE C_)=(if D a b then (-1:C_) else 1)•ad a b:=by
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mMP,mSA,sE1,a5]
 by_cases h:i=n j a
 · rw[iP h]
   cases D a b<;>cases D b j<;>simp
 · rw[iN h];simp
private lemma cI (A B:O3):(A*B).map (sRE C_)=A.map (sRE C_)*B.map (sRE C_):=by ext x y;simp[mMA,map_sum,map_mul]
private lemma cU (A:O3):(A.map (sRE C_))ᴴ=Aᴴ.map (sRE C_):=by ext x y;simp[mCT]
private lemma eG (U:O3) (p:Y):a7 (U.map (sRE C_)) p=a7 U p:=by
 unfold a7
 refine sC rfl fun q _=>?_
 split_ifs with f
 · rfl
 · have a:a8 (U.map (sRE C_)) p q=(if D p.1 p.2 then (-1:R_) else 1)*(if D q.1 q.2 then (-1:R_) else 1)*a8 U p q:=by
     have e:(a8 (U.map (sRE C_)) p q:C_)=(((if D p.1 p.2 then (-1:R_) else 1)*(if D q.1 q.2 then (-1:R_) else 1)*a8 U p q:R_):C_):=by
       rw[av,cU]
       have b:∀ M:O3,b8 (M.map (sRE C_))=star (b8 M):=by intro M;simp[b8,map_div₀,map_sum,Complex.star_def]
       have d:ad p.1 p.2=(if D p.1 p.2 then (-1:C_) else 1)•(ad p.1 p.2).map (sRE C_):=by rw[cS,sS];cases D p.1 p.2<;>simp
       have c:ad q.1 q.2=(if D q.1 q.2 then (-1:C_) else 1)•(ad q.1 q.2).map (sRE C_):=by rw[cS,sS];cases D q.1 q.2<;>simp
       conv_lhs=>rw[d,c]
       simp only[sM,mS,b0,<- cI];rw[b,<- av,Complex.star_def,Complex.conj_ofReal]
       cases D p.1 p.2<;>cases D q.1 q.2<;>simp<;>ring
     exact_mod_cast e
   rw[a,mul_pow,mul_pow]
   cases D p.1 p.2<;>cases D q.1 q.2<;>norm_num
private lemma eE (U:O3):bM (U.map (sRE C_))=bM U:=by
 unfold bM
 refine sC rfl fun p _=>?_
 split_ifs
 · rfl
 · exact eG U p
private lemma ce {α:Type*} (s:Finset α) (f:α->R_) (c:R_):(∑ x ∈ s,f x)/c=∑ x ∈ s,f x/c:=by simp only[div_eq_mul_inv,Finset.sum_mul]
private lemma cf (c:R_):(∑ _:Y,c)=64*c:=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul];norm_num
private lemma dv (u v ε:R_) (hε:ε=1\/ε=-1):((u - ε*v)/r2_)^4+((v+ε*u)/r2_)^4=(u^4+v^4)/2+3*u^2*v^2:=by
 have a:r2_^4=4:=by
   calc r2_^4=(r2_^2)^2:=by ring
     _ = 4:=by rw[aN];norm_num
 rw[div_pow,div_pow,a];rcases hε with rfl | rfl<;>ring
private lemma cq (a b:F8) (s:B_) (U:O3) (p:Y) (h:E a b p.1 p.2=false):a7 (o a b s*U) p=a7 U p:=by
 unfold a7
 refine sC rfl fun q _=>?_
 split_ifs with c
 · rfl
 · rw[b7,iP h]
private lemma cp (a b:F8) (s:B_) (U:O3) (p:Y) (h:E a b p.1 p.2=true):a7 (o a b s*U) p+a7 (o a b s*U) (n a p.1,n b p.2)=(a7 U p+a7 U (n a p.1,n b p.2))/2+3*∑ q:Y,if q=(0,0) then 0 else (a8 U p q)^2*(a8 U (n a p.1,n b p.2) q)^2:=by
 let p':Y:=(n a p.1,n b p.2)
 have j:E a b p'.1 p'.2=true:=by simp only[p',aV,cy,Bool.false_xor,h]
 have d:(n a p'.1,n b p'.2)=p:=by rcases p with ⟨l,k⟩;simp[p',bc]
 have c:ae a b p'.1 p'.2=-ae a b p.1 p.2:=dK a b p.1 p.2 h;unfold a7;rw[<- sA,<- sA,ce,mSu,<- sA]
 refine sC rfl fun q _=>?_
 split_ifs with m
 · simp
 · have g:¬ (E a b p.1 p.2=false):=by simp[h]
   have e:¬ (E a b p'.1 p'.2=false):=by simp[j]
   rw[b7 a b s U p q,iN g,b7 a b s U p' q,iN e,d,c]
   have hε:(((if s then (-1:Z_) else 1)*ae a b p.1 p.2:Z_):R_)=1\/(((if s then (-1:Z_) else 1)*ae a b p.1 p.2:Z_):R_)=-1:=by
     rcases aP a b p.1 p.2 with i | i<;>
       cases s<;>(push_cast;simp[i])
   have f:(((if s then (-1:Z_) else 1)*-ae a b p.1 p.2:Z_):R_)=-(((if s then (-1:Z_) else 1)*ae a b p.1 p.2:Z_):R_):=by rw[mul_neg,iCN]
   rw[f,neg_mul,sub_neg_eq_add,dv (a8 U p q) (a8 U p' q) _ hε];ring
private lemma dz (a b:F8) (s:B_) (U:O3) (p:Y) (h:E a b p.1 p.2=true):(a7 U p+a7 U (n a p.1,n b p.2))/2<=a7 (o a b s*U) p+a7 (o a b s*U) (n a p.1,n b p.2):=by
 rw[cp a b s U p h]
 have c:0<=∑ q:Y,if q=(0,0) then 0 else (a8 U p q)^2*(a8 U (n a p.1,n b p.2) q)^2:=by apply Finset.sum_nonneg;intro q _;split_ifs<;>positivity
 linarith
private lemma dy (a b:F8) (s:B_) (U:O3) (p:Y) (h:E a b p.1 p.2=true):a7 (o a b s*U) p+a7 (o a b s*U) (n a p.1,n b p.2)<=2*(a7 U p+a7 U (n a p.1,n b p.2)):=by
 rw[cp a b s U p h]
 have c:∑ q:Y,(if q=(0,0) then (0:R_) else (a8 U p q)^2*(a8 U (n a p.1,n b p.2) q)^2)<=(a7 U p+a7 U (n a p.1,n b p.2))/2:=by
   unfold a7;rw[<- sA,ce];apply Finset.sum_le_sum;intro q _;split_ifs
   · simp
   · nlinarith [sq_nonneg ((a8 U p q)^2-(a8 U (n a p.1,n b p.2) q)^2)]
 linarith
private def cB (a b:F8):Y ≃ Y where
 toFun p:=(n a p.1,n b p.2)
 invFun p:=(n a p.1,n b p.2)
 left_inv p:=by rcases p with ⟨d,c⟩;simp[bc]
 right_inv p:=by rcases p with ⟨d,c⟩;simp[bc]
private lemma dt (a b:F8) (f:Y->R_):∑ p:Y,(if E a b p.1 p.2=true then f (n a p.1,n b p.2) else 0)=∑ p:Y,(if E a b p.1 p.2=true then f p else 0):=by
 rw[<- eSC (cB a b)]
 refine sC rfl fun p _=>?_
 simp only[cB,Equiv.coe_fn_mk,aV,cy,Bool.false_xor,bc]
private lemma bb (a b:F8) (U:O3):bM U=(∑ p:Y,if p≠(0,0)/\E a b p.1 p.2=false then a7 U p else 0)+(∑ p:Y,if E a b p.1 p.2=true then a7 U p else 0):=by
 unfold bM;rw[<- sA]
 refine sC rfl fun p _=>?_
 by_cases c:p=(0,0)
 · subst c;simp[aA]
 · cases h:E a b p.1 p.2<;>simp[c,h]
private lemma ct (a b:F8) (s:B_) (U:O3):(∑ p:Y,if p≠(0,0)/\E a b p.1 p.2=false then a7 (o a b s*U) p else 0)=(∑ p:Y,if p≠(0,0)/\E a b p.1 p.2=false then a7 U p else 0):=
 sC rfl fun p _=>by split_ifs with h;exact cq a b s U p h.2;rfl
private lemma bf (a b:F8) (f:Y->R_):(∑ p:Y,if E a b p.1 p.2=true then f p+f (n a p.1,n b p.2) else 0)=2*(∑ p:Y,if E a b p.1 p.2=true then f p else 0):=by
 have c:=dt a b f
 have h:(∑ p:Y,if E a b p.1 p.2=true then f p+f (n a p.1,n b p.2) else 0)=(∑ p:Y,if E a b p.1 p.2=true then f p else 0)+(∑ p:Y,if E a b p.1 p.2=true then f (n a p.1,n b p.2) else 0):=by rw[<- sA];refine sC rfl fun p _=>by split_ifs<;>simp
 rw[h,c];ring
private lemma e5 (a b:F8) (s:B_) (U:O3):(bM U+∑ p:Y,if p≠(0,0)/\E a b p.1 p.2=false then a7 U p else 0)/2<=bM (o a b s*U):=by
 have g:=bb a b (o a b s*U);have f:=bb a b U;have d:=ct a b s U;have c:(∑ p:Y,if E a b p.1 p.2=true then (a7 U p+a7 U (n a p.1,n b p.2))/2 else 0)<=(∑ p:Y,if E a b p.1 p.2=true then a7 (o a b s*U) p+a7 (o a b s*U) (n a p.1,n b p.2) else 0):=
   Finset.sum_le_sum fun p _=>by split_ifs with h;exact dz a b s U p h;exact le_refl 0
 have e:(∑ p:Y,if E a b p.1 p.2=true then (a7 U p+a7 U (n a p.1,n b p.2))/2 else 0)=(∑ p:Y,if E a b p.1 p.2=true then a7 U p else 0):=by
   rw[show (∑ p:Y,if E a b p.1 p.2=true then (a7 U p+a7 U (n a p.1,n b p.2))/2 else 0)=(∑ p:Y,if E a b p.1 p.2=true then a7 U p+a7 U (n a p.1,n b p.2) else 0)/2 by
     rw[ce];refine sC rfl fun p _=>by split_ifs<;>simp,bf]
   ring
 rw[e,bf] at c;linarith
private lemma c5 (a b:F8) (s:B_) (U:O3) (d:∀ p q:Y,E a b p.1 p.2=true->q≠(0,0)->a8 U p q=0\/a8 U (n a p.1,n b p.2) q=0):2*bM (o a b s*U)=2*bM U - ∑ p:Y,if E a b p.1 p.2=true then a7 U p else 0:=by
 have k:=bb a b (o a b s*U);have j:=bb a b U;have f:=ct a b s U
 have e:(∑ p:Y,if E a b p.1 p.2=true then a7 (o a b s*U) p+a7 (o a b s*U) (n a p.1,n b p.2) else 0)=(∑ p:Y,if E a b p.1 p.2=true then a7 U p+a7 U (n a p.1,n b p.2) else 0)/2:=by
   rw[ce]
   refine sC rfl fun p _=>?_
   split_ifs with g
   · rw[cp a b s U p g]
     have c:(∑ q:Y,if q=(0,0) then (0:R_) else (a8 U p q)^2*(a8 U (n a p.1,n b p.2) q)^2)=0:=
       Finset.sum_eq_zero fun q _=>by
         split_ifs with i;rfl;rcases d p q g i with h | h<;>simp[h]
     rw[c];ring
   · simp
 rw[bf,bf] at e;linarith
private lemma cu (a b:F8) (s:B_) (U:O3):bM (o a b s*U)<=bM U+∑ p:Y,if E a b p.1 p.2=true then a7 U p else 0:=by
 have f:=bb a b (o a b s*U);have e:=bb a b U;have d:=ct a b s U
 have c:(∑ p:Y,if E a b p.1 p.2=true then a7 (o a b s*U) p+a7 (o a b s*U) (n a p.1,n b p.2) else 0)<=2*(∑ p:Y,if E a b p.1 p.2=true then a7 U p+a7 U (n a p.1,n b p.2) else 0):=by
   rw[mSu];exact Finset.sum_le_sum fun p _=>by
     split_ifs with h;exact dy a b s U p h;simp
 rw[bf,bf] at c;linarith
private lemma dG (a b:F8) (s:B_) (U:O3):bM (o a b s*U)<=2*bM U:=by
 have e:=cu a b s U;have d:=bb a b U
 have c:0<=∑ p:Y,if p≠(0,0)/\E a b p.1 p.2=false then a7 U p else 0:=by
   apply Finset.sum_nonneg;intro p _;split_ifs
   · exact dI U p
   · exact le_refl 0
 linarith
private lemma bZ (f:Y->R_):(∑ p:Y,f p)=f (0,0)+∑ p:Y,if p=(0,0) then 0 else f p:=by
 have b:f (0,0)=∑ p:Y,if p=(0,0) then f p else 0:=by simp[sI]
 rw[b,<- sA]
 refine sC rfl fun p _=>?_
 by_cases a:p=(0,0)<;>simp[a]
private lemma dc (v:Y):(∑ p:Y,if E v.1 v.2 p.1 p.2=false then (1:R_) else -1)=if v=(0,0) then 64 else 0:=by
 by_cases g:v=(0,0)
 · subst g;simp only[dP,↓reduceIte,cf];norm_num
 · rw[iN g]
   have i:∃ e:Y,E v.1 v.2 e.1 e.2=true:=by
     rcases v with ⟨a,b⟩
     by_contra hall
     push_neg at hall
     have l:a=0:=by
       have:∀ d:F8,D a d=false:=by intro d;have h:=hall (0,d);simpa [E,aJ] using h
       revert this;fin_cases a<;>decide
     have k:b=0:=by
       have:∀ c:F8,D b c=false:=by intro c;have h:=hall (c,0);simpa [E,aJ] using h
       revert this;fin_cases b<;>decide
     exact g (Prod.ext l k)
   rcases i with ⟨e,j⟩
   have f:(∑ p:Y,if E v.1 v.2 p.1 p.2=false then (1:R_) else -1)=-(∑ p:Y,if E v.1 v.2 p.1 p.2=false then (1:R_) else -1):=by
     conv_lhs=>rw[<- eSC (cB e.1 e.2)]
     rw[<- Finset.sum_neg_distrib]
     refine sC rfl fun p _=>?_
     simp only[cB,Equiv.coe_fn_mk,aV,j]
     cases E v.1 v.2 p.1 p.2<;>simp
   linarith
private lemma ey:bM 1=63:=by
 have b:∀ p:Y,p≠(0,0)->a7 1 p=1:=by
   intro p c;unfold a7;rw[sE p]
   · simp[c,cE]
   · intro q _ hqp;split_ifs<;>simp[cE,Ne.symm hqp]
   · intro h;exact absurd (sU _) h
 unfold bM
 have h:(∑ p:Y,if p=(0,0) then (0:R_) else a7 1 p)=∑ p:Y,if p=(0,0) then (0:R_) else 1:=by
   refine sC rfl fun p _=>?_
   split_ifs with c
   · rfl
   · exact b p c
 rw[h];simp only[Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const,nsmul_eq_mul,mO1]
 have a:(Finset.univ.filter (fun p:Y=>¬ p=(0,0))).card=63:=by decide
 rw[a];norm_num
private lemma c9 (r:Y) (s:B_) (p q:Y):a8 (o r.1 r.2 s) p q=if E r.1 r.2 p.1 p.2=false then (if p=q then 1 else 0) else ((if p=q then (1:R_) else 0)-(((if s then (-1:Z_) else 1)*ae r.1 r.2 p.1 p.2:Z_):R_)*(if (n r.1 p.1,n r.2 p.2)=q then 1 else 0))/r2_:=by have h:=b7 r.1 r.2 s 1 p q;simp only[mO1,cE] at h;exact h
private lemma c7 (r:Y) (t:r≠(0,0)) (s:B_) (p:Y) (m:p≠(0,0)):a7 (o r.1 r.2 s) p=if E r.1 r.2 p.1 p.2=false then 1 else 1/2:=by
 by_cases a:E r.1 r.2 p.1 p.2=false
 · rw[iP a]
   have l:o r.1 r.2 s=o r.1 r.2 s*1:=(mO1 _).symm;rw[l,cq r.1 r.2 s 1 p a];unfold a7;rw[sE p]
   · simp[m,cE]
   · intro q _ hqp;split_ifs<;>simp[cE,Ne.symm hqp]
   · intro h;exact absurd (sU _) h
 · rw[iN a]
   let p':Y:=(n r.1 p.1,n r.2 p.2)
   have e:E r.1 r.2 p.1 p.2=true:=by cases h:E r.1 r.2 p.1 p.2<;>simp_all
   have b:p'≠p:=by
     intro k;rcases Prod.mk.inj k with ⟨l,x⟩
     have v:r.1=0:=by have:=cA (fun z=>n z p.1) l;rw[ay,aH] at this;exact this
     have u:r.2=0:=by have:=cA (fun z=>n z p.2) x;rw[ay,aH] at this;exact this
     exact t (Prod.ext v u)
   have d:p'≠(0,0):=by
     intro k
     have c:E r.1 r.2 p'.1 p'.2=true:=by simp[p',aV,cy,e]
     rw[k] at c;simp[aA] at c
   have w:r2_^4=4:=by
     calc r2_^4=(r2_^2)^2:=by ring
       _ = 4:=by rw[aN];norm_num
   have j:(((if s then (-1:Z_) else 1)*ae r.1 r.2 p.1 p.2:Z_):R_)^4=1:=by
     rcases aP r.1 r.2 p.1 p.2 with i | i<;>
       cases s<;>simp[i]<;>norm_num
   unfold a7
   have g:(∑ q:Y,if q=(0,0) then (0:R_) else (a8 (o r.1 r.2 s) p q)^4)=(a8 (o r.1 r.2 s) p p)^4+(a8 (o r.1 r.2 s) p p')^4:=by
     rw[<- Finset.sum_subset (Finset.subset_univ ({p,p'}:Finset Y))]
     · rw[Finset.sum_pair b.symm,iN m,iN d]
     · intro q _ hq
       simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hq;split_ifs with y
       · rfl
       · rw[c9,iN a,iN (Ne.symm hq.1),iN (Ne.symm hq.2)];simp
   rw[g,c9,c9,iN a,iN a,iP rfl,iN b,iN b.symm,iP rfl];simp only[mul_zero,sub_zero,mO1,zero_sub,div_pow,w]
   have f:(-(((if s then (-1:Z_) else 1)*ae r.1 r.2 p.1 p.2:Z_):R_))^4=1:=by
     rw[show (-(((if s then (-1:Z_) else 1)*ae r.1 r.2 p.1 p.2:Z_):R_))^4=(((if s then (-1:Z_) else 1)*ae r.1 r.2 p.1 p.2:Z_):R_)^4 by ring]
     exact j
   rw[f];norm_num
private lemma d7 (r:Y) (g:r≠(0,0)) (s:B_):bM (o r.1 r.2 s)=47:=by
 have a:=dc r;rw[iN g] at a
 have d:(∑ p:Y,if p=(0,0) then (0:R_) else if E r.1 r.2 p.1 p.2=false then 1 else 1/2)=47:=by
   have c:∀ p:Y,(if E r.1 r.2 p.1 p.2=false then (1:R_) else 1/2)=3/4+(1/4)*(if E r.1 r.2 p.1 p.2=false then (1:R_) else -1):=by intro p;cases E r.1 r.2 p.1 p.2<;>norm_num
   have f:(∑ p:Y,if E r.1 r.2 p.1 p.2=false then (1:R_) else 1/2)=48:=by simp only[c,sA,<- mSu,a,mul_zero,add_zero,cf];norm_num
   have b:=bZ (fun p:Y=>if E r.1 r.2 p.1 p.2=false then (1:R_) else 1/2);simp only[aA,↓reduceIte] at b;linarith
 unfold bM;rw[<- d]
 refine sC rfl fun p _=>?_
 by_cases e:p=(0,0)
 · simp[e]
 · rw[iN e,iN e,c7 r g s p e]
private lemma bT (r:Y) (s:B_) (p q:Y) (b:q≠p) (c:q≠(n r.1 p.1,n r.2 p.2)):a8 (o r.1 r.2 s) p q=0:=by
 rw[c9]
 by_cases a:E r.1 r.2 p.1 p.2=false
 · rw[iP a,iN (Ne.symm b)]
 · rw[iN a,iN (Ne.symm b),iN (Ne.symm c)];simp
private lemma e2 (a b:Y) (A:a≠(0,0)) (C:b≠(0,0)) (y:a≠b) (g s:B_) (p:Y) (B:p≠(0,0)):a7 (o b.1 b.2 s*o a.1 a.2 g) p=if E b.1 b.2 p.1 p.2=false then (if E a.1 a.2 p.1 p.2=false then 1 else 1/2) else ((if E a.1 a.2 p.1 p.2=false then (1:R_) else 1/2)+(if E a.1 a.2 (n b.1 p.1) (n b.2 p.2)=false then 1 else 1/2))/4:=by
 by_cases c:E b.1 b.2 p.1 p.2=false
 · rw[iP c,cq b.1 b.2 s _ p c,c7 a A g p B]
 · rw[iN c]
   let p':Y:=(n b.1 p.1,n b.2 p.2)
   have k:E b.1 b.2 p.1 p.2=true:=by cases h:E b.1 b.2 p.1 p.2<;>simp_all
   have i:p'≠(0,0):=by
     intro j
     have d:E b.1 b.2 p'.1 p'.2=true:=by simp[p',aV,cy,k]
     rw[j] at d;simp[aA] at d
   have l:∀ q:Y,a8 (o a.1 a.2 g) p q*a8 (o a.1 a.2 g) p' q=0:=by
     intro q
     by_cases f:q=p\/q=(n a.1 p.1,n a.2 p.2)
     · have x:q≠p':=by
         rcases f with e | hqp2
         · rw[e];intro j;rcases Prod.mk.inj j with ⟨r,m⟩;exact C (Prod.ext ((au a.1 b.1 p.1).1 r) ((au a.2 b.2 p.2).1 m))
         · rw[hqp2];intro j;rcases Prod.mk.inj j with ⟨r,m⟩;exact y (Prod.ext ((au a.1 b.1 p.1).2.1 r) ((au a.2 b.2 p.2).2.1 m))
       have w:q≠(n a.1 p'.1,n a.2 p'.2):=by
         rcases f with e | hqp2
         · rw[e];intro j;rcases Prod.mk.inj j with ⟨r,m⟩;exact y (Prod.ext ((au a.1 b.1 p.1).2.2.1 r) ((au a.2 b.2 p.2).2.2.1 m))
         · rw[hqp2];intro j;rcases Prod.mk.inj j with ⟨r,m⟩;exact C (Prod.ext ((au a.1 b.1 p.1).2.2.2 r) ((au a.2 b.2 p.2).2.2.2 m))
       rw[bT a g p' q x w,mul_zero]
     · push_neg at f;rw[bT a g p q f.1 f.2,zero_mul]
   have G:r2_^4=4:=by
     calc r2_^4=(r2_^2)^2:=by ring
       _ = 4:=by rw[aN];norm_num
   have hε4:(((if s then (-1:Z_) else 1)*ae b.1 b.2 p.1 p.2:Z_):R_)^4=1:=by
     rcases aP b.1 b.2 p.1 p.2 with t | t<;>
       cases s<;>simp[t]<;>norm_num
   rw[<- c7 a A g p B,<- c7 a A g p' i];unfold a7;rw[<- sA,ce]
   refine sC rfl fun q _=>?_
   split_ifs with I
   · simp
   · rw[b7,iN c,div_pow,G]
     set u:=a8 (o a.1 a.2 g) p q;set v:=a8 (o a.1 a.2 g) p' q;set ε:=(((if s then (-1:Z_) else 1)*ae b.1 b.2 p.1 p.2:Z_):R_);have z:u*v=0:=l q;rcases mul_eq_zero.mp z with F | hv
     · rw[F];simp only[zero_sub,zero_pow (by norm_num:4≠0),zero_add]
       have:(- (ε*v))^4=ε^4*v^4:=by ring
       rw[this,hε4,oM]
     · rw[hv];simp
private def cL (p q:Y):Y:=(n p.1 q.1,n p.2 q.2)
private lemma dd (u v p:Y):(if E u.1 u.2 p.1 p.2=false then (1:R_) else -1)*(if E v.1 v.2 p.1 p.2=false then (1:R_) else -1)=(if E (n u.1 v.1) (n u.2 v.2) p.1 p.2=false then (1:R_) else -1):=by
 have h:E (n u.1 v.1) (n u.2 v.2) p.1 p.2=xor (E u.1 u.2 p.1 p.2) (E v.1 v.2 p.1 p.2):=by rw[cz,aV,cz p.1 p.2 u.1 u.2,cz p.1 p.2 v.1 v.2]
 rw[h]
 cases E u.1 u.2 p.1 p.2<;>cases E v.1 v.2 p.1 p.2<;>norm_num
private lemma db {u v:Y} (a:u≠v):cL u v≠(0,0):=by
 intro b;rcases Prod.mk.inj b with ⟨f,e⟩
 have d:u.1=v.1:=by have:=cA (fun z=>n z v.1) f;rw[ay,aC] at this;exact this
 have c:u.2=v.2:=by have:=cA (fun z=>n z v.2) e;rw[ay,aC] at this;exact this
 exact a (Prod.ext d c)
private lemma bY (a b e:Y) (M:a≠(0,0)) (L:b≠(0,0)) (z:a≠b) (h3:e≠(0,0)) (I G:B_):bM (o b.1 b.2 G*o a.1 a.2 I)=35/\17<=∑ p:Y,if p≠(0,0)/\E e.1 e.2 p.1 p.2=false then a7 (o b.1 b.2 G*o a.1 a.2 I) p else 0:=by
 let U:=o b.1 b.2 G*o a.1 a.2 I;let χ:Y->Y->R_:=fun v p=>if E v.1 v.2 p.1 p.2=false then 1 else -1;let r12:Y:=cL a b;have l:r12≠(0,0):=db z;let m:R_:=if E a.1 a.2 b.1 b.2=false then 3/16 else 1/8;let q:R_:=3/16;let d:R_:=if E a.1 a.2 b.1 b.2=false then 1/16 else 1/8
 have f:∀ p:Y,p≠(0,0)->a7 U p=9/16+m*χ a p+q*χ b p+d*χ r12 p:=by
   intro p t;rw[e2 a b M L z I G p t];have hχ12:χ r12 p=χ a p*χ b p:=(dd a b p).symm;rw[hχ12];have i:E a.1 a.2 (n b.1 p.1) (n b.2 p.2)=xor (E a.1 a.2 b.1 b.2) (E a.1 a.2 p.1 p.2):=aV _ _ _ _ _ _;rw[i];simp only[χ,m,q,d]
   cases E a.1 a.2 b.1 b.2<;>cases E a.1 a.2 p.1 p.2<;>
     cases E b.1 b.2 p.1 p.2<;>norm_num
 have s:(9/16:R_)+m*χ a (0,0)+q*χ b (0,0)+d*χ r12 (0,0)=1:=by
   simp only[χ,aA,↓reduceIte,mO1,m,q,d]
   cases E a.1 a.2 b.1 b.2<;>norm_num
 have j:∀ (c:R_) (v:Y),(∑ p:Y,c*χ v p)=if v=(0,0) then 64*c else 0:=
   fun c v=>by rw[<- mSu,dc];split_ifs<;>ring
 have R:bM U=35:=by
   have r:(∑ p:Y,(9/16+m*χ a p+q*χ b p+d*χ r12 p))=36:=by simp only[sA,cf,j,M,L,l,↓reduceIte];norm_num
   have k:(∑ p:Y,(9/16+m*χ a p+q*χ b p+d*χ r12 p))=1+bM U:=by rw[bZ (fun p=>9/16+m*χ a p+q*χ b p+d*χ r12 p),s];apply cA (1+·);unfold bM;exact sC rfl fun p _=>by by_cases t:p=(0,0)<;>simp[t,f]
   linarith
 have x:17<=∑ p:Y,if p≠(0,0)/\E e.1 e.2 p.1 p.2=false then a7 U p else 0:=by
   let g:Y->R_:=fun p=>9/16+m*χ a p+q*χ b p+d*χ r12 p
   have A:∀ p:Y,(if p≠(0,0)/\E e.1 e.2 p.1 p.2=false then a7 U p else 0)=(if p=(0,0) then 0 else g p*((1+χ e p)/2)):=fun p=>by
     by_cases t:p=(0,0)
     · simp[t]
     · rw[iN t,f p t];simp only[g,χ]
       cases h:E e.1 e.2 p.1 p.2<;>simp[t,h]
   have r:∑ p:Y,g p*((1+χ e p)/2)=18+(if a=e then 32*m else 0)+(if b=e then 32*q else 0)+(if r12=e then 32*d else 0):=by
     have C:∀ p:Y,g p*((1+χ e p)/2)=9/32+(m/2)*χ a p+(q/2)*χ b p+(d/2)*χ r12 p+(9/32)*χ e p+(m/2)*χ (cL a e) p+(q/2)*χ (cL b e) p+(d/2)*χ (cL r12 e) p:=fun p=>by
       have P:∀ u v:Y,χ (cL u v) p=χ u p*χ v p:=fun u v=>(dd u v p).symm;simp only[g,P];ring
     have B:∀ u:Y,(cL u e=(0,0))↔(u=e):=fun u=>
       ⟨fun Q=>by by_contra K;exact db K Q,fun K=>by subst K;simp[cL,aH]⟩
     simp only[C,sA,cf,j,M,L,l,h3,B,↓reduceIte];split_ifs<;>ring
   have k:∑ p:Y,g p*((1+χ e p)/2)=1+∑ p:Y,if p=(0,0) then 0 else g p*((1+χ e p)/2):=by rw[bZ (fun p=>g p*((1+χ e p)/2)),show g (0,0)=1 from s];simp[χ,aA]
   have F:0<=m:=by simp only[m];split_ifs<;>norm_num
   have y:0<=d:=by simp only[d];split_ifs<;>norm_num
   have w:18<=∑ p:Y,g p*((1+χ e p)/2):=by rw[r];simp only[q];split_ifs<;>linarith
   rw[k] at w;simp only[A];linarith
 exact ⟨R,x⟩
private lemma ex (L:List (Y×B_)) (f:L.length<=3) (c:∀ x ∈ L,x.1≠(0,0)):26<=bM (aa L):=by
 match L with
 | []=>simp only[aa,List.map_nil,List.prod_nil,ey];norm_num
 | [a]=>
   simp only[aa,List.map_cons,List.map_nil,lP,List.prod_nil,mO1];rw[d7 a.1 (c a (by simp)) a.2];norm_num
 | [b,a]=>
   simp only[aa,List.map_cons,List.map_nil,lP,List.prod_nil,mO1]
   have g:=c a (by simp);have k:=c b (by simp)
   by_cases d:a.1=b.1
   · rw[<- d,c8];split_ifs
     · have h:=cr _ 1 (bp a.1.1 a.1.2 b.2);rw[mO1,ey] at h;linarith
     · rw[c3 w_ ab 1,ey];norm_num
   · have h:=(bY a.1 b.1 a.1 g k d g a.2 b.2).1;linarith
 | [e,b,a]=>
   simp only[aa,List.map_cons,List.map_nil,lP,List.prod_nil,mO1]
   have g:=c a (by simp);have k:=c b (by simp);have j:=c e (by simp)
   by_cases d:a.1=b.1
   · rw[<- d,c8];split_ifs
     · rw[cT _ _ (bp a.1.1 a.1.2 b.2),d7 e.1 j e.2];norm_num
     · rw[mS,mO1,c3 w_ ab,d7 e.1 j e.2];norm_num
   · have l:=e5 e.1.1 e.1.2 e.2 (o b.1.1 b.1.2 b.2*o a.1.1 a.1.2 a.2)
     have i:=bY a.1 b.1 e.1 g k d j a.2 b.2;linarith
 | _ :: _ :: _ :: _ :: _=>simp at f;omega
private lemma al (u v:F8):N u=N v↔u=v:=
 eN.injective.eq_iff
private def ak:O3:=mDi fun x:B3=>if x=0 then (-1:C_) else 1
private def ba (a b c d:F8):Z_:=
 if a≠c then 0
 else if a=0 then (if b=d then 2 else 0)
 else if b=d then 1
 else if D a (n b d)=false then -1
 else 0
private lemma cW (p q:Y):2*a8 ak p q=(ba p.1 p.2 q.1 q.2:R_):=by
 rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
 have I:(2:C_)*(a8 ak (a,b) (c,d):C_)=((ba a b c d:Z_):C_):=by
   rw[av]
   have i:akᴴ=ak:=by ext x y;simp only[ak,mCT,mD];split_ifs<;>simp_all
   rw[i]
   have A:∀ x:F8,(ad a b*ak*ad c d*ak) (N x) (N x)=if a=c then (if D a b then I_ else 1)*(if D c d then I_ else 1)*(if D b (n x c)=false then 1 else -1)*(if D d x=false then 1 else -1)*(if n x c=0 then -1 else 1)*(if x=0 then -1 else 1) else 0:=by
     intro x;simp only[mMA,ak,mD];rw[sE (N x)]
     · simp only[↓reduceIte]
       rw[sE (N (n x c))]
       · simp only[a5,<- cF,al]
         rw[sE (N (n x c))]
         · simp only[a5,↓reduceIte,<- cF,al]
           have j:(x=n (n x c) a)↔(a=c):=by revert x c a;decide
           by_cases e:a=c
           · rw[iP (j.mpr e),iP e];ring
           · rw[iN (mt j.mp e),iN e];ring
         · intro z _ hz;simp[hz]
         · intro h;exact absurd (sU _) h
       · intro y _ hy
         rw[<- O y,a5]
         have B:W y≠n x c:=fun G=>hy (by rw[<- G,O])
         rw[iN B];simp
       · intro h;exact absurd (sU _) h
     · intro z _ hz;simp[hz]
     · intro h;exact absurd (sU _) h
   simp only[b8,A]
   by_cases e:a=c
   · subst e;simp only[↓reduceIte,ba,ne_eq,not_true_eq_false]
     by_cases u:a=0
     · subst u
       simp only[↓reduceIte,a9,bFT,oM,aF]
       have m:∀ x:F8,(if D b x=false then (1:C_) else -1)*(if D d x=false then 1 else -1)*(if x=0 then -1 else 1)*(if x=0 then -1 else 1)=if D (n b d) x=false then 1 else -1:=fun x=>by
         rw[mul_assoc,show (if x=0 then (-1:C_) else 1)*(if x=0 then -1 else 1)=1 by
           split_ifs<;>norm_num,mO1,bg]
         cases D b x<;>cases D d x<;>simp
       simp only[m,cj,ca];split_ifs<;>norm_num
     · simp only[u,↓reduceIte]
       have w:∀ x:F8,(if D a b then I_ else 1)*(if D a d then I_ else 1)*(if D b (n x a)=false then 1 else -1)*(if D d x=false then 1 else -1)*(if n x a=0 then -1 else 1)*(if x=0 then -1 else 1)=((if D a b then I_ else 1)*(if D a d then I_ else 1)*(if D b a=false then 1 else -1))*((if D (n b d) x=false then 1 else -1)*(if x=a\/x=0 then -1 else 1)):=fun x=>by
         have F:(if D b (n x a)=false then (1:C_) else -1)*(if D d x=false then 1 else -1)=(if D b a=false then 1 else -1)*(if D (n b d) x=false then 1 else -1):=by rw[aD,bg];cases D b x<;>cases D b a<;>cases D d x<;>simp
         have C:(if n x a=0 then (-1:C_) else 1)*(if x=0 then -1 else 1)=if x=a\/x=0 then -1 else 1:=by
           simp only[ca]
           by_cases f:x=a<;>by_cases g:x=0
           · exact absurd (f.symm.trans g) u
           · simp[f,g,u]
           · simp[f,g,u,Ne.symm u]
           · simp[f,g]
         calc _ = ((if D a b then I_ else 1)*(if D a d then I_ else 1))*
               ((if D b (n x a)=false then 1 else -1)*(if D d x=false then 1 else -1))*
               ((if n x a=0 then -1 else 1)*(if x=0 then -1 else 1)):=by ring
           _ = _:=by rw[F,C];ring
       simp only[w,<- mSu]
       have v:∀ x:F8,(if D (n b d) x=false then (1:C_) else -1)*(if x=a\/x=0 then -1 else 1)=(if D (n b d) x=false then 1 else -1)-(if x=0 then 2 else 0)-(if x=a then (if D (n b d) a=false then 2 else -2) else 0):=fun x=>by
         by_cases l:x=0
         · subst l;simp[Ne.symm u,aJ];norm_num
         · by_cases j:x=a
           · subst j;simp only[l,or_false,↓reduceIte,sub_zero]
             cases D (n b d) x<;>simp<;>norm_num
           · simp[l,j]
       simp only[v,Finset.sum_sub_distrib,sI,sU,↓reduceIte,cj,ca,ap (n b d) a]
       by_cases t:b=d
       · subst t;simp only[↓reduceIte,aH,aJ]
         have s:(if D a b then I_ else 1)*(if D a b then I_ else 1)*(if D b a=false then 1 else -1)=1:=by rw[ap b a];cases D a b<;>simp[Isq]
         rw[s];norm_num
       · rw[iN t,iN t]
         by_cases k:D a (n b d)=false
         · rw[iP k,iP k]
           have r:D a d=D a b:=by rw[aD] at k;cases F:D a b<;>cases C:D a d<;>simp_all
           have s:(if D a b then I_ else 1)*(if D a d then I_ else 1)*(if D b a=false then 1 else -1)=1:=by rw[r,ap b a];cases D a b<;>simp[Isq]
           rw[s];norm_num
         · rw[iN k,iN k];simp
   · simp[ba,e]
 exact_mod_cast I
private inductive br
 | CNOT (c t:F3) (a:c≠t)
 | S (q:F3)
 | CZ (d b:F3) (a:d≠b)
private def aE:br->Y->Y
 | .CNOT c t _,(a,b)=>
   let ac:=(a.val >>> c.val) &&& 1;let bt:=(b.val >>> t.val) &&& 1
   (⟨(a.val^^^(ac <<< t.val)) % 8,nML _ (by omega)⟩,⟨(b.val^^^(bt <<< c.val)) % 8,nML _ (by omega)⟩)
 | .S q,(a,b)=>
   let aq:=(a.val >>> q.val) &&& 1
   (a,⟨(b.val^^^(aq <<< q.val)) % 8,nML _ (by omega)⟩)
 | .CZ e d _,(a,b)=>
   let g:=(a.val >>> e.val) &&& 1;let f:=(a.val >>> d.val) &&& 1
   (a,⟨(b.val^^^(g <<< d.val)^^^(f <<< e.val)) % 8,nML _ (by omega)⟩)
private def af (c t:F3) (x:B3):B3:=
 Function.update x t (x t+x c)
private lemma cY (c t:F3):af c t 0=0:=by funext j;unfold af;by_cases h:j=t<;>simp[h]
private lemma dQ (a b:Fin 2):b+a+a=b:=by fin_cases a<;>fin_cases b<;>decide
private lemma dR (a b u v:Fin 2):(a+b)+(u+v)=(a+u)+(b+v):=by fin_cases a<;>fin_cases b<;>fin_cases u<;>fin_cases v<;>decide
private lemma ai (c t:F3) (a:c≠t) (x:B3):af c t (af c t x)=x:=by
 funext j;unfold af
 by_cases b:j=t
 · subst b;simp only[Function.update_self,Function.update_of_ne a];exact dQ (x c) (x j)
 · simp[Function.update_of_ne b]
private lemma df (c t:F3) (x y:B3):af c t (x+y)=af c t x+af c t y:=by
 funext j;unfold af
 by_cases a:j=t
 · subst a;simp only[Function.update_self,Pi.add_apply];exact dR (x j) (y j) (x c) (y c)
 · simp[Function.update_of_ne a]
private def a6:br->O3
 | .CNOT c t _=>Matrix.of fun x y:B3=>if x=af c t y then 1 else 0
 | .S q=>mDi fun x:B3=>if x q=1 then I_ else 1
 | .CZ b a _=>mDi fun x:B3=>if x b=1/\x a=1 then -1 else 1
private lemma dm (d:B3->C_) (a:∀ x,d x*star (d x)=1):mDi d*(mDi d)ᴴ=1/\(mDi d)ᴴ*mDi d=1:=by
 have b:(mDi d)ᴴ=mDi (fun x=>star (d x)):=by
   ext x y;simp only[mCT,mD]
   by_cases h:x=y
   · subst h;simp
   · simp[h,Ne.symm h]
 rw[b];constructor
 · rw[mDM];ext x y;simp only[mD,m1,a]
 · rw[mDM]
   ext x y;simp only[mD,m1]
   by_cases h:x=y
   · subst h;rw[iP rfl,iP rfl,mul_comm,a]
   · simp[h]
private lemma e0 (c t:F3) (a:c≠t):(a6 (.CNOT c t a))ᴴ=a6 (.CNOT c t a):=by
 ext x y;simp only[a6,mCT,mO];have b:(y=af c t x)↔(x=af c t y):=
   ⟨fun h=>by subst h;rw[ai c t a],fun h=>by subst h;rw[ai c t a]⟩
 by_cases h:x=af c t y
 · rw[iP (b.mpr h),iP h];simp
 · rw[iN (mt b.mp h),iN h];simp
private lemma bW (g:br):a6 g*(a6 g)ᴴ=1/\(a6 g)ᴴ*a6 g=1:=by
 cases g with
 | CNOT c t hne=>
   have a:a6 (.CNOT c t hne)*a6 (.CNOT c t hne)=1:=by
     ext x y;simp only[a6,mMA,mO,m1];rw[sE (af c t x)]
     · have b:(af c t x=af c t y)↔(x=y):=
         ⟨fun h=>by have:=cA (af c t) h;rwa [ai c t hne,ai c t hne] at this,fun h=>by rw[h]⟩
       simp[ai c t hne,b]
     · intro z _ hz;simp[show x≠af c t z from fun h=>hz (by rw[h,ai c t hne])]
     · intro h;exact absurd (sU _) h
   rw[e0 c t hne];exact ⟨a,a⟩
 | S q=>exact dm _ fun x=>by split_ifs<;>simp[Isq]
 | CZ e d hne=>exact dm _ fun x=>by split_ifs<;>norm_num
private lemma dW (g:br):a6 g*ak*(a6 g)ᴴ=ak:=by
 have d:=(bW g).1
 suffices h:a6 g*ak=ak*a6 g by
   rw[h,mA,d,mO1]
 cases g with
 | CNOT c t hne=>
   ext x y;simp only[a6,ak,mMA,mD,mO];rw[sE y,sE x]
   · by_cases b:x=af c t y
     · subst b
       have a:(af c t y=0)↔(y=0):=by
         constructor
         · intro h;have:=cA (af c t) h;rw[ai c t hne,cY] at this;exact this
         · intro h;subst h;exact cY c t
       simp[a]
     · simp[b]
   · intro z _ a;simp[Ne.symm a]
   · intro h;exact absurd (sU _) h
   · intro z _ a;simp[a]
   · intro h;exact absurd (sU _) h
 | S q=>
   ext x y;simp only[a6,ak,mDM,mD];ring_nf
 | CZ f e hne=>
   ext x y;simp only[a6,ak,mDM,mD];ring_nf
private lemma ek:∀ q1' q2':F3,q1'≠q2'->∀ a' y:F8,D ⟨((((a'.val >>> q1'.val) &&& 1) <<< q2'.val)^^^(((a'.val >>> q2'.val) &&& 1) <<< q1'.val)) % 8,nML _ (by omega)⟩ y=xor (D ⟨(1 <<< q1'.val) % 8,nML _ (by omega)⟩ a' && D ⟨(1 <<< q2'.val) % 8,nML _ (by omega)⟩ y) (D ⟨(1 <<< q2'.val) % 8,nML _ (by omega)⟩ a' && D ⟨(1 <<< q1'.val) % 8,nML _ (by omega)⟩ y):=by decide
private lemma dn (d:B3->C_) (a b b':F8) (s:B_) (h:∀ j:F8,d (N (n j a))*((if D a b then I_ else 1)*(if D b j=false then 1 else -1))*star (d (N j))=(if s then (-1:C_) else 1)*((if D a b' then I_ else 1)*(if D b' j=false then 1 else -1))):mDi d*ad a b*(mDi d)ᴴ=V a b' s:=by
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mMA,mD,mCT];rw[sE (N j)]
 · rw[sE (N i)]
   · simp only[↓reduceIte,a5,J,mSA,sE1]
     by_cases c:i=n j a
     · rw[iP c,iP c,c];exact h j
     · rw[iN c,iN c];simp
   · intro z _ hz;simp[Ne.symm hz]
   · intro e;exact absurd (sU _) e
 · intro z _ hz;simp[Ne.symm hz]
 · intro e;exact absurd (sU _) e
private lemma bX (g:br) (p:Y):∃ s:B_,a6 g*ad p.1 p.2*(a6 g)ᴴ=V (aE g p).1 (aE g p).2 s:=by
 rcases p with ⟨a,b⟩
 cases g with
 | CNOT c t hne=>
   let m:F8->F8:=fun u=>⟨(u.val^^^(((u.val >>> c.val) &&& 1) <<< t.val)) % 8,nML _ (by omega)⟩
   let U:F8->F8:=fun u=>⟨(u.val^^^(((u.val >>> t.val) &&& 1) <<< c.val)) % 8,nML _ (by omega)⟩
   have r:∀ u:F8,af c t (N u)=N (m u):=by
     have d:∀ c' t':F3,c'≠t'->∀ u:F8,∀ j:F3,af c' t' (N u) j=N ⟨(u.val^^^(((u.val >>> c'.val) &&& 1) <<< t'.val)) % 8,nML _ (by omega)⟩ j:=by decide
     intro u;funext j;exact d c t hne u j
   have e:∀ u v:F8,D u (m v)=D (U u) v:=by
     have d:∀ c' t':F3,c'≠t'->∀ u v:F8,D u ⟨(v.val^^^(((v.val >>> c'.val) &&& 1) <<< t'.val)) % 8,nML _ (by omega)⟩=D ⟨(u.val^^^(((u.val >>> t'.val) &&& 1) <<< c'.val)) % 8,nML _ (by omega)⟩ v:=by decide
     intro u v;exact d c t hne u v
   have Q:∀ u:F8,m (m u)=u:=fun u=>by
     rw[<- al,<- r,<- r,ai c t hne]
   have A:D (m a) (U b)=D a b:=by rw[ap,<- e,Q,ap]
   refine ⟨false,?_⟩
   ext x y;rw[<- O x,<- O y]
   generalize W x=i;generalize W y=j;rw[e0 c t hne];simp only[mMA,a6,mO];rw[sE (af c t (N j))]
   · simp only[ai c t hne,↓reduceIte,mO1]
     rw[sE (af c t (N i))]
     · simp only[ai c t hne,↓reduceIte,oM]
       simp only[r,b6,a5,aE]
       have P:(m i=n (m j) a)↔(i=n j (m a)):=by rw[<- al (m i) (n (m j) a),cG,<- r,<- r,<- al i (n j (m a)),cG,<- r];exact ⟨fun h=>by have:=cA (af c t) h;rwa [ai c t hne,df,ai c t hne] at this,fun h=>by rw[h,df,ai c t hne]⟩
       change (if m i=n (m j) a then _ else 0)=(if i=n j (m a) then _ else 0);simp only[P];rw[e b j,A]
     · intro z _ hz;simp[show N i≠af c t z from fun h=>hz (by rw[h,ai c t hne])]
     · intro h;exact absurd (sU _) h
   · intro z _ hz;simp[hz]
   · intro h;exact absurd (sU _) h
 | S q=>
   let b':F8:=⟨(b.val^^^(((a.val >>> q.val) &&& 1) <<< q.val)) % 8,nML _ (by omega)⟩
   have C:b'=if D (ag q) a=true then n b (ag q) else b:=by
     have d:∀ q':F3,∀ a' b':F8,(⟨(b'.val^^^(((a'.val >>> q'.val) &&& 1) <<< q'.val)) % 8,nML _ (by omega)⟩:F8)=if D (ag q') a'=true then n b' (ag q') else b':=by decide
     exact d q a b
   refine ⟨D (ag q) a && D a b,?_⟩
   change mDi (fun x:B3=>if x q=1 then I_ else 1)*ad a b*(mDi (fun x:B3=>if x q=1 then I_ else 1))ᴴ=V a b' _
   refine dn _ a b b' _ fun j=>?_
   simp only[bs,aD,C]
   cases R:D (ag q) a
   · simp only[bFT,↓reduceIte,Bool.false_and,Bool.xor_false,oM]
     cases D (ag q) j<;>cases D a b<;>cases D b j<;>simp[Isq]<;>ring
   · simp only[↓reduceIte,Bool.true_and,aD,bg,ap a (ag q),R]
     cases D a b<;>cases D (ag q) j<;>cases D b j<;>simp[Isq]<;>ring
 | CZ k f hne=>
   let M:F8:=⟨((((a.val >>> k.val) &&& 1) <<< f.val)^^^(((a.val >>> f.val) &&& 1) <<< k.val)) % 8,nML _ (by omega)⟩
   let b':F8:=⟨(b.val^^^(((a.val >>> k.val) &&& 1) <<< f.val)^^^(((a.val >>> f.val) &&& 1) <<< k.val)) % 8,nML _ (by omega)⟩
   have B:b'=n b M:=by
     have d:∀ q1' q2':F3,∀ a' b':F8,(⟨(b'.val^^^(((a'.val >>> q1'.val) &&& 1) <<< q2'.val)^^^(((a'.val >>> q2'.val) &&& 1) <<< q1'.val)) % 8,nML _ (by omega)⟩:F8)=n b' ⟨((((a'.val >>> q1'.val) &&& 1) <<< q2'.val)^^^(((a'.val >>> q2'.val) &&& 1) <<< q1'.val)) % 8,nML _ (by omega)⟩:=by decide
     exact d k f a b
   have l:∀ y:F8,D b' y=xor (D b y) (xor (D (ag k) a && D (ag f) y) (D (ag f) a && D (ag k) y)):=
     fun y=>by rw[B,bg];exact cA (xor (D b y)) (ek k f hne a y)
   have w:D a b'=D a b:=by
     rw[ap,l a,ap b a]
     cases D (ag k) a<;>cases D (ag f) a<;>cases D a b<;>rfl
   refine ⟨D (ag k) a && D (ag f) a,?_⟩
   change mDi (fun x:B3=>if x k=1/\x f=1 then (-1:C_) else 1)*ad a b*(mDi (fun x:B3=>if x k=1/\x f=1 then (-1:C_) else 1))ᴴ=V a b' _
   refine dn _ a b b' _ fun j=>?_
   simp only[bs,aD,w,l j]
   have F:∀ L K I G:B_,(if xor I L=true/\xor G K=true then (-1:C_) else 1)*star (if I=true/\G=true then (-1:C_) else 1)=(if (L && K)=true then (-1:C_) else 1)*(if xor (L && G) (K && I)=false then 1 else -1):=fun L K I G=>by
     cases L<;>cases K<;>cases I<;>cases G<;>simp
   have hx:∀ x y:B_,(if xor x y=false then (1:C_) else -1)=(if x=false then 1 else -1)*(if y=false then 1 else -1):=fun x y=>by
     cases x<;>cases y<;>simp
   rw[hx,<- mul_assoc,mul_comm _ (star _),<- mul_assoc];have hs:=F (D (ag k) a) (D (ag f) a) (D (ag k) j) (D (ag f) j)
   calc _ = ((if xor (D (ag k) j) (D (ag k) a)=true/\xor (D (ag f) j) (D (ag f) a)=true then (-1:C_) else 1)*star (if D (ag k) j=true/\D (ag f) j=true then (-1:C_) else 1))*
            ((if D a b=true then I_ else 1)*(if D b j=false then 1 else -1)):=by ring
     _ = _:=by rw[hs];ring
private lemma bv (g:br):ax (a6 g):=by
 have c:=bW g
 refine ⟨c.1,c.2,?_⟩
 intro P hP;rcases (aI P).mp hP with ⟨a,b,s,rfl⟩;rcases bX g (a,b) with ⟨t,d⟩
 refine ⟨V (aE g (a,b)).1 (aE g (a,b)).2 (xor s t),aj _ _ _,?_⟩
 have e:a6 g*ad a b=V (aE g (a,b)).1 (aE g (a,b)).2 t*a6 g:=by rw[<- d,mA,c.2,mO1]
 rw[J a b s,mS,e,<- sM,J,J,sS];congr 2;cases s<;>cases t<;>simp
private lemma dL (g:br) (p:Y) (s:B_):∃ s':B_,a6 g*o p.1 p.2 s*(a6 g)ᴴ=o (aE g p).1 (aE g p).2 s':=by
 rcases bX g p with ⟨t,b⟩;set G:=a6 g;have a:G*Gᴴ=1:=(bW g).1
 refine ⟨xor s t,?_⟩
 have c:G*V p.1 p.2 s*Gᴴ=V (aE g p).1 (aE g p).2 (xor s t):=by rw[J p.1 p.2 s,mS,sM,b,J,J,sS];congr 1;cases s<;>cases t<;>simp
 rw[o,o,aL,aL,mAd,aM,mS,mS,sM,sM,mO1,a,c]
private def a4 (w:List br) (p:Y):Y:=
 w.foldl (fun q g=>aE g q) p
private def ao (w:List br):O3:=
 w.foldl (fun M g=>a6 g*M) 1
private lemma cg (w:List br):ax (ao w):=by
 induction w using List.reverseRecOn with
 | nil=>
   refine ⟨by simp[ao],by simp[ao],fun P a=>⟨P,a,by simp[ao]⟩⟩
 | append_singleton w g ih=>
   have h:ao (w++[g])=a6 g*ao w:=by simp[ao,List.foldl_append]
   rw[h];exact bE (bv g) ih
private lemma ch (w:List br):ao w*ak*(ao w)ᴴ=ak:=by
 induction w using List.reverseRecOn with
 | nil=>simp[ao]
 | append_singleton w g ih=>
   have h:ao (w++[g])=a6 g*ao w:=by simp[ao,List.foldl_append]
   rw[h,mCM]
   calc a6 g*ao w*ak*((ao w)ᴴ*(a6 g)ᴴ)
       = a6 g*(ao w*ak*(ao w)ᴴ)*(a6 g)ᴴ:=by simp only[mA]
     _ = ak:=by rw[ih,dW]
private lemma aZ (w:List br) (p:Y) (s:B_):∃ s':B_,ao w*o p.1 p.2 s*(ao w)ᴴ=o (a4 w p).1 (a4 w p).2 s':=by
 induction w using List.reverseRecOn with
 | nil=>exact ⟨s,by simp[ao,a4]⟩
 | append_singleton w g ih=>
   rcases ih with ⟨d,b⟩;rcases dL g (a4 w p) d with ⟨c,a⟩
   refine ⟨c,?_⟩
   have e:ao (w++[g])=a6 g*ao w:=by simp[ao,List.foldl_append]
   have f:a4 (w++[g]) p=aE g (a4 w p):=by simp[a4,List.foldl_append]
   rw[e,f,mCM]
   calc a6 g*ao w*o p.1 p.2 s*((ao w)ᴴ*(a6 g)ᴴ)
       = a6 g*(ao w*o p.1 p.2 s*(ao w)ᴴ)*(a6 g)ᴴ:=by simp only[mA]
     _ = o (aE g (a4 w p)).1 (aE g (a4 w p)).2 c:=by rw[b,a]
private lemma bR {K:O3} (a:ax K) (M:O3):bM M=bM (K*M*Kᴴ):=by rw[cT _ _ (aS a),cr _ _ a]
private lemma am {K:O3} (a:ax K) (A B:O3):K*(A*B)*Kᴴ=(K*A*Kᴴ)*(K*B*Kᴴ):=by simp only[mA];rw[<- mA Kᴴ K,a.2.1,oM]
private lemma ev (w:List br) (a:Y) (c:B_):∃ s1':B_,bM (o a.1 a.2 c*ak)=bM (o (a4 w a).1 (a4 w a).2 s1'*ak):=by have d:=cg w;rcases aZ w a c with ⟨s1',b⟩;exact ⟨s1',by rw[bR d,am d,b,ch]⟩
private lemma eu (w:List br) (b a:Y) (g f:B_):∃ s1' s2':B_,bM (o a.1 a.2 f*o b.1 b.2 g*ak)=bM (o (a4 w a).1 (a4 w a).2 s2'*o (a4 w b).1 (a4 w b).2 s1'*ak):=by have e:=cg w;rcases aZ w b g with ⟨s1',d⟩;rcases aZ w a f with ⟨s2',c⟩;exact ⟨s1',s2',by rw[bR e,am e,am e,d,c,ch]⟩
private lemma et (w:List br) (b a p3:Y) (i h g:B_):∃ s1' s2' s3':B_,bM (o p3.1 p3.2 g*o a.1 a.2 h*o b.1 b.2 i*ak)=bM (o (a4 w p3).1 (a4 w p3).2 s3'*o (a4 w a).1 (a4 w a).2 s2'*o (a4 w b).1 (a4 w b).2 s1'*ak):=by
 have f:=cg w;rcases aZ w b i with ⟨s1',e⟩;rcases aZ w a h with ⟨s2',d⟩;rcases aZ w p3 g with ⟨s3',c⟩;exact ⟨s1',s2',s3',by
   rw[bR f,am f,am f,am f,e,d,c,ch]⟩
private lemma di (b:F8):ax (ad 0 b):=by
 refine ⟨by rw[be,bJ],by rw[be,bJ],?_⟩
 intro P hP;rcases (aI P).mp hP with ⟨c,d,s,rfl⟩
 refine ⟨V c d (xor s (D b c)),aj c d _,?_⟩
 by_cases f:D b c=false
 · have a:E 0 b c d=false:=by simp[E,a9,f]
   simp[f,J,mS,sM,aG a]
 · have e:D b c=true:=by cases h:D b c<;>simp_all
   have a:E 0 b c d=true:=by simp[E,a9,e]
   rw[e,J c d s,J c d (xor s true),mS,az a,smul_neg,sM,<- neg_smul];congr 1;cases s<;>simp
private lemma e1 (b:F8):ad 0 b*ak*(ad 0 b)ᴴ=ak:=by
 rw[be]
 have a:ad 0 b*ak=ak*ad 0 b:=by
   ext x y;rw[<- O x,<- O y]
   generalize W x=i;generalize W y=j;simp only[mMA,ak,mD];rw[sE (N j),sE (N i)]
   · simp only[a5,aF]
     by_cases c:i=j
     · subst c;simp[mul_comm]
     · simp[c]
   · intro z _ hz;simp[Ne.symm hz]
   · intro h;exact absurd (sU _) h
   · intro z _ hz;simp[hz]
   · intro h;exact absurd (sU _) h
 rw[a,mA,bJ,mO1]
private lemma c4 (z:F8) (p:Y) (s:B_):ad 0 z*o p.1 p.2 s*(ad 0 z)ᴴ=o p.1 p.2 (xor s (D z p.1)):=by
 rw[be];simp only[o,aL,mAd,aM,mS,sM,mO1,bJ];congr 2
 by_cases c:D z p.1=false
 · have a:E 0 z p.1 p.2=false:=by simp[E,a9,c]
   rw[J,mS,sM,aG a,mA,bJ,mO1,c,Bool.xor_false,J]
 · have b:D z p.1=true:=by cases h:D z p.1<;>simp_all
   have a:E 0 z p.1 p.2=true:=by simp[E,a9,b]
   rw[J,mS,sM,az a,mNM,mA,bJ,mO1,b,smul_neg,J,<- neg_smul];congr 1;cases s<;>simp
private lemma de (p:Y) (s:B_):(o p.1 p.2 s).map (sRE C_)=(star omega)•o p.1 p.2 (!(xor s (D p.1 p.2))):=by
 have e:(o p.1 p.2 s).map (sRE C_)=(((1:C_)+star omega)/2)•(1:O3)+(((1:C_)-star omega)/2)•V p.1 p.2 (xor s (D p.1 p.2)):=by
   ext x y;simp only[o,aL,mMP,mAA,mSA,sE1,map_add,map_mul,map_div₀,map_sub,map_one,map_ofNat,Complex.star_def]
   have b:(sRE C_) ((1:O3) x y)=(1:O3) x y:=by simp only[m1];split_ifs<;>simp
   rw[b]
   have c:(V p.1 p.2 s).map (sRE C_)=V p.1 p.2 (xor s (D p.1 p.2)):=by
     rw[J,J];ext u v;simp only[mMP,mSA,sE1,map_mul];have d:=congrFun (congrFun (cS p.1 p.2) u) v;simp only[mMP,mSA,sE1] at d;rw[d,<- mul_assoc];congr 1
     cases s<;>cases D p.1 p.2<;>simp
   have a:=congrFun (congrFun c x) y;simp only[mMP] at a;rw[a]
 rw[e,<- aR (aU p.1 p.2 _),aY (aU p.1 p.2 _)];congr 1;unfold o;congr 1
 cases xor s (D p.1 p.2)<;>simp[b6,bu]
private lemma dJ:ak.map (sRE C_)=ak:=by ext x y;simp only[ak,mMP,mD];split_ifs<;>simp
private lemma eD (z:F8) (b a:Y) (e d:B_):bM (o a.1 a.2 d*o b.1 b.2 e*ak)=bM (o a.1 a.2 (xor d (D z a.1))*o b.1 b.2 (xor e (D z b.1))*ak):=by have c:=di z;rw[bR c,am c,am c,c4,c4,e1]
private lemma eC (z:F8) (c b a:Y) (g f e:B_):bM (o a.1 a.2 e*o b.1 b.2 f*o c.1 c.2 g*ak)=bM (o a.1 a.2 (xor e (D z a.1))*o b.1 b.2 (xor f (D z b.1))*o c.1 c.2 (xor g (D z c.1))*ak):=by have d:=di z;rw[bR d,am d,am d,am d,c4,c4,c4,e1]
private lemma bl:star w_*star (star omega)=1:=by rw[star_star,mul_comm];exact ab
private lemma e6 (c b a:Y) (f e d:B_):bM (o a.1 a.2 d*o b.1 b.2 e*o c.1 c.2 f*ak)=bM (o a.1 a.2 (!(xor d (D a.1 a.2)))*o b.1 b.2 (!(xor e (D b.1 b.2)))*o c.1 c.2 (!(xor f (D c.1 c.2)))*ak):=by rw[<- eE];simp only[cI,de,dJ,sM,mS];rw[c3 _ bl,c3 _ bl,c3 _ bl]
private lemma e7 (b a:Y) (d c:B_):bM (o a.1 a.2 c*o b.1 b.2 d*ak)=bM (o a.1 a.2 (!(xor c (D a.1 a.2)))*o b.1 b.2 (!(xor d (D b.1 b.2)))*ak):=by rw[<- eE];simp only[cI,de,dJ,sM,mS];rw[c3 _ bl,c3 _ bl]
private def cM (b a:F3) (h:b≠a):List br:=
 [.CNOT b a h,.CNOT a b h.symm,.CNOT b a h]
private def aw (v:F8) (k:N_):B_:=((v.val >>> k) &&& 1) == 1
private def bI (c:B_) (g:br):List br:=if c then [g] else []
private def cm (d:Y):List br:=
 let (a,b):=d
 if a.val == 0 then
   let c:=if aw b 0 then [] else if aw b 1 then cM 0 1 (by decide) else cM 0 2 (by decide)
   let (_,g):=a4 c d
   c++bI (aw g 1) (.CNOT 1 0 (by decide))++bI (aw g 2) (.CNOT 2 0 (by decide))
 else
   let c:=if aw a 0 then [] else if aw a 1 then cM 0 1 (by decide) else cM 0 2 (by decide)
   let (h,_):=a4 c d
   let f:=c++bI (aw h 1) (.CNOT 0 1 (by decide))++bI (aw h 2) (.CNOT 0 2 (by decide))
   let (_,e):=a4 f d
   f++bI (aw e 0) (.S 0)++bI (aw e 1) (.CZ 0 1 (by decide))++bI (aw e 2) (.CZ 0 2 (by decide))
private def bw (d:Y):List br:=
 let (a,b):=d
 if a.val == 0 then
   let f:=if aw b 1 then [] else cM 1 2 (by decide)
   let (_,h):=a4 f d
   let g:=f++bI (aw h 2) (.CNOT 2 1 (by decide))
   g++bI (aw (a4 g d).2 0) (.CNOT 0 1 (by decide))
 else if aw a 0 then
   let e:=bI (aw a 1) (.CNOT 0 1 (by decide))++bI (aw a 2) (.CNOT 0 2 (by decide))
   let (_,c):=a4 e d
   e++bI (aw c 0) (.S 0)++bI (aw c 1) (.CZ 0 1 (by decide))++bI (aw c 2) (.CZ 0 2 (by decide))
 else
   let f:=if aw a 1 then [] else cM 1 2 (by decide)
   let e:=f++bI (aw (a4 f d).1 2) (.CNOT 1 2 (by decide))
   let (_,c):=a4 e d
   e++bI (aw c 0) (.CZ 0 1 (by decide))++bI (aw c 1) (.S 1)++bI (aw c 2) (.CZ 1 2 (by decide))
private def bx (c:Y):List br:=
 let (a,b):=c
 if (a.val >>> 1) == 0 then
   if (b.val >>> 1) == 0 then []
   else
     let e:=if aw b 1 then [] else cM 1 2 (by decide)
     let d:=e++bI (aw (a4 e c).2 2) (.CNOT 2 1 (by decide))
     let (_,g):=a4 d c
     d++bI (aw g 0 && aw g 1) (.CNOT 1 0 (by decide))
 else
   let e:=if aw a 1 then [] else cM 1 2 (by decide)
   let d:=e++bI (aw (a4 e c).1 2) (.CNOT 1 2 (by decide))
   let f:=d++bI (aw (a4 d c).1 0) (.CNOT 1 0 (by decide))
   let (_,b3):=a4 f c
   f++bI (aw b3 1) (.S 1)++bI (aw b3 2) (.CZ 1 2 (by decide))
private def cs (c e:Y):List br:=
 let a:=cm c;let d:=a4 a c;let b:=a4 a e
 if d == (0,1) then a++bw b else a++bx b
private def cC (b a:Y):B_:=
 (b == (0,1) && (a == (0,2) || a == (1,0) || a == (2,0))) ||
 (b == (1,0) && (a == (0,1) || a == (0,2) || a == (1,1) || a == (1,2) || a == (2,0) || a == (2,1)))
private lemma dO (a:Y) (b:a≠(0,0)):a4 (cm a) a=(0,1)\/a4 (cm a) a=(1,0):=by
 have h:∀ p:Y,p≠(0,0)->(a4 (cm p) p == (0,1) || a4 (cm p) p == (1,0))=true:=by decide
 have c:=h a b;simp only[Bool.or_eq_true,beq_iff_eq] at c;exact c
private lemma em (g:br):aE g (0,0)=(0,0):=by cases g<;>simp[aE]
private lemma eA (g:br):Function.Injective (aE g):=by
 intro c a heq;rcases bX g c with ⟨h,k⟩;rcases bX g a with ⟨b,p⟩;rw[heq] at k;have f:=bW g
 have j:ad c.1 c.2=(a6 g)ᴴ*V (aE g a).1 (aE g a).2 h*a6 g:=by rw[<- k];simp only[<- mA,f.2,oM];rw[mA,f.2,mO1]
 have i:ad a.1 a.2=(a6 g)ᴴ*V (aE g a).1 (aE g a).2 b*a6 g:=by rw[<- p];simp only[<- mA,f.2,oM];rw[mA,f.2,mO1]
 have d:V c.1 c.2 false=V a.1 a.2 (xor h b):=by
   rw[b6,j,J,J,mS,sM]
   have e:(a6 g)ᴴ*ad (aE g a).1 (aE g a).2*a6 g=(if b then (-1:C_) else 1)•ad a.1 a.2:=by
     rw[i,J,mS,sM,sS]
     cases b<;>simp
   rw[e,sS];congr 1;cases h<;>cases b<;>simp
 rcases co d with ⟨m,l⟩;exact Prod.ext m l
private lemma b5 (b a:List br) (p:Y):a4 (b++a) p=a4 a (a4 b p):=by simp[a4,List.foldl_append]
private lemma ed (w:List br):a4 w (0,0)=(0,0):=by
 induction w using List.reverseRecOn with
 | nil=>rfl
 | append_singleton w g ih=>
   rw[b5,ih];simp[a4,em]
private lemma dH (w:List br):Function.Injective (a4 w):=by
 induction w using List.reverseRecOn with
 | nil=>intro p q h;exact h
 | append_singleton w g ih=>
   intro p q h;rw[b5,b5] at h;exact ih (eA g h)
private lemma dE:∀ a:Y,a≠(0,0)->a≠(0,1)->a4 (bw a) (0,1)=(0,1)/\cC (0,1) (a4 (bw a) a)=true:=by decide
private lemma dF:∀ a:Y,a≠(0,0)->a≠(1,0)->a4 (bx a) (1,0)=(1,0)/\cC (1,0) (a4 (bx a) a)=true:=by decide
private lemma dq (g j:Y) (q:g≠(0,0)) (p:j≠(0,0)) (l:g≠j):cC (a4 (cs g j) g) (a4 (cs g j) j)=true:=by
 unfold cs;set k:=cm g;set h:=a4 k g;set f:=a4 k j
 have c:f≠(0,0):=by intro m;apply p;apply dH k;rw[ed];exact m
 have a:f≠h:=by intro m;apply l;exact (dH k m).symm
 rcases dO g q with i | i
 · have b:h=(0,1):=i
   have e:(h == (0,1))=true:=by rw[b];rfl
   rw[iP e,b5,b5];change cC (a4 (bw f) h) (a4 (bw f) f)=true;rw[b] at a ⊢;have d:=dE f c a;rw[d.1];exact d.2
 · have b:h=(1,0):=i
   have e:¬ ((h == (0,1))=true):=by rw[b];decide
   rw[iN e,b5,b5];change cC (a4 (bx f) h) (a4 (bx f) f)=true;rw[b] at a ⊢;have d:=dF f c a;rw[d.1];exact d.2
private def bd (z:Z_×Z_):R_:=(z.1:R_)+(z.2:R_)*r2_
private lemma d5:bd (0,0)=0:=by simp[bd]
private lemma eF (x:Z_×Z_):bd (2*x.2,x.1)=r2_*bd x:=by
 simp only[bd,iCM,iCO]
 calc (2:R_)*(x.2:R_)+(x.1:R_)*r2_
     = (r2_^2)*(x.2:R_)+(x.1:R_)*r2_:=by rw[aN]
   _ = r2_*((x.1:R_)+(x.2:R_)*r2_):=by ring
private def b9 (z:Z_×Z_):Z_×Z_:=
 let b:=z.1*z.1;let a:=z.2*z.2
 (b*b+12*b*a+4*a*a,4*b*z.1*z.2+8*z.1*a*z.2)
private lemma ea (z:Z_×Z_):(bd z)^4=bd (b9 z):=by
 simp only[bd,b9,iCA,iCM,iCO];have a:r2_^2=2:=aN
 have c:r2_^3=2*r2_:=by
   calc r2_^3=r2_^2*r2_:=by ring
     _ = 2*r2_:=by rw[a]
 have b:r2_^4=4:=by
   calc r2_^4=(r2_^2)^2:=by ring
     _ = 4:=by rw[a];norm_num
 calc ((z.1:R_)+(z.2:R_)*r2_)^4
     = (z.1:R_)^4+4*(z.1:R_)^3*(z.2:R_)*r2_+6*(z.1:R_)^2*(z.2:R_)^2*(r2_^2)+4*(z.1:R_)*(z.2:R_)^3*(r2_^3)+(z.2:R_)^4*(r2_^4):=by ring
   _ = _:=by rw[a,c,b];ring
private def e9 (x y:Z_×Z_):Z_×Z_:=(x.1+y.1,x.2+y.2)
private lemma eO (x y:Z_×Z_):bd (e9 x y)=bd x+bd y:=by simp only[bd,e9,iCA];ring
private def ah (a:Y) (b:B_) (p q:Y):Z_×Z_:=
 if E a.1 a.2 p.1 p.2=false then
   (0,ba p.1 p.2 q.1 q.2)
 else
   let sgn:Z_:=(if b then -1 else 1)*ae a.1 a.2 p.1 p.2
   (ba p.1 p.2 q.1 q.2-sgn*ba (n a.1 p.1) (n a.2 p.2) q.1 q.2,0)
private lemma bQ (b:Y) (c:B_) (p q:Y):2*r2_*a8 (o b.1 b.2 c*ak) p q=bd (ah b c p q):=by
 rw[b7];unfold ah
 by_cases a:E b.1 b.2 p.1 p.2=false
 · rw[iP a,iP a];simp only[bd,iC0,zero_add];rw[<- cW p q];ring
 · rw[iN a,iN a];simp only[bd,iC0,zero_mul,add_zero,iCS,iCM];rw[<- cW p q,<- cW (n b.1 p.1,n b.2 p.2) q];have d:=bo;field_simp [d]
private def bj (a:Y) (f:B_) (c:Y) (b:B_) (p q:Y):Z_×Z_:=
 if E a.1 a.2 p.1 p.2=false then
   let v:=ah c b p q
   (2*v.2,v.1)
 else
   let sgn:Z_:=(if f then -1 else 1)*ae a.1 a.2 p.1 p.2;let e:=ah c b p q;let d:=ah c b (n a.1 p.1,n a.2 p.2) q
   (e.1-sgn*d.1,e.2-sgn*d.2)
private lemma dk (a:Y) (e:B_) (b:Y) (d:B_) (p q:Y):4*a8 (o a.1 a.2 e*o b.1 b.2 d*ak) p q=bd (bj a e b d p q):=by
 rw[mA,b7];unfold bj
 by_cases c:E a.1 a.2 p.1 p.2=false
 · rw[iP c,iP c,eF,<- bQ]
   calc 4*a8 (o b.1 b.2 d*ak) p q
       = (r2_^2)*(2*a8 (o b.1 b.2 d*ak) p q):=by rw[aN];ring
     _ = r2_*(2*r2_*a8 (o b.1 b.2 d*ak) p q):=by ring
 · rw[iN c,iN c]
   have f:bd ((ah b d p q).1-((if e then (-1:Z_) else 1)*ae a.1 a.2 p.1 p.2)*(ah b d (n a.1 p.1,n a.2 p.2) q).1,(ah b d p q).2-((if e then (-1:Z_) else 1)*ae a.1 a.2 p.1 p.2)*(ah b d (n a.1 p.1,n a.2 p.2) q).2)=bd (ah b d p q)-(((if e then (-1:Z_) else 1)*ae a.1 a.2 p.1 p.2:Z_):R_)*bd (ah b d (n a.1 p.1,n a.2 p.2) q):=by simp only[bd,iCS,iCM];ring
   rw[f,<- bQ,<- bQ];have h:=bo;have g:=aN;field_simp [h];ring_nf;rw[g];ring
private lemma c0 (a b c d:F8) (h:a≠c):ba a b c d=0:=by simp[ba,h]
private lemma aB (a:Y) (b:B_) (p q:Y) (d:p.1≠q.1) (c:n a.1 p.1≠q.1):ah a b p q=(0,0):=by unfold ah;split_ifs<;>simp[c0 _ _ _ _ d,c0 _ _ _ _ c]
private lemma cl (b:Y) (g:B_) (c:Y) (d:B_) (p q:Y) (f:p.1≠q.1) (e:n c.1 p.1≠q.1) (i:n b.1 p.1≠q.1) (h:n c.1 (n b.1 p.1)≠q.1):bj b g c d p q=(0,0):=by
 unfold bj
 by_cases a:E b.1 b.2 p.1 p.2=false
 · rw[iP a];dsimp only;rw[aB c d p q f e];rfl
 · rw[iN a];dsimp only;rw[aB c d p q f e,aB c d (n b.1 p.1,n b.2 p.2) q i h];simp only[Prod.mk.injEq,mul_zero,sub_zero,and_self]
private def b4:List (F8):=[0,1,2,3,4,5,6,7]
private lemma bC (f:F8->R_):(∑ x:F8,f x)=(b4.map f).sum:=by simp[Fin.sum_univ_eight,b4,add_assoc]
private def cV (a b c d:F8):List (F8):=
 let l1:=[a];let l2:=if b == a then l1 else b :: l1;let l3:=if c == a || c == b then l2 else c :: l2
 if d == a || d == b || d == c then l3 else d :: l3
private lemma bS (l:List (F8)) (c:l.Nodup) (f:F8->R_):(l.map f).sum=∑ x ∈ l.toFinset,f x:=by
 induction l with
 | nil=>simp
 | cons a t ih=>
   rw[List.nodup_cons] at c
   have b:a ∉ t.toFinset:=by simpa [List.mem_toFinset] using c.1
   rw[List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert b,ih c.2]
private lemma dp (a b c d:F8):(cV a b c d).Nodup:=by unfold cV;have e:([a]:List (F8)).Nodup:=List.nodup_singleton a;split_ifs<;>simp_all [List.nodup_cons]
private lemma cX (a b c d x:F8):x ∈ cV a b c d↔x=a\/x=b\/x=c\/x=d:=by
 unfold cV;set l1:List (F8):=[a];set l2:List (F8):=if b == a then l1 else b :: l1;set l3:List (F8):=if c == a || c == b then l2 else c :: l2
 have j:x ∈ l1↔x=a:=by simp[l1]
 have i:x ∈ l2↔x=a\/x=b:=by
   dsimp only [l2];by_cases h:b=a
   · subst h;simp[j]
   · have k:(b == a)=false:=beq_false_of_ne h;simp[k,j,or_comm]
 have g:x ∈ l3↔x=a\/x=b\/x=c:=by
   dsimp only [l3];by_cases h:c=a\/c=b
   · have f:(c == a || c == b)=true:=by rcases h with rfl | rfl<;>simp
     simp only[f,↓reduceIte,i];rcases h with rfl | rfl<;>tauto
   · have f:(c == a || c == b)=false:=by
       push_neg at h;simp[beq_false_of_ne h.1,beq_false_of_ne h.2]
     simp only[f,bFT,↓reduceIte,List.mem_cons,i];tauto
 by_cases h:d=a\/d=b\/d=c
 · have e:(d == a || d == b || d == c)=true:=by rcases h with rfl | rfl | rfl<;>simp
   simp only[e,↓reduceIte,g];rcases h with rfl | rfl | rfl<;>tauto
 · have e:(d == a || d == b || d == c)=false:=by
     push_neg at h;simp[beq_false_of_ne h.1,beq_false_of_ne h.2.1,beq_false_of_ne h.2.2]
   simp only[e,bFT,↓reduceIte,List.mem_cons,g];tauto
private def cb (b:Y) (h:B_) (c:Y) (i:B_) (p:Y):Z_×Z_:=
 let d:=cV p.1 (n c.1 p.1) (n b.1 p.1) (n c.1 (n b.1 p.1))
 d.foldl (fun e g=>b4.foldl (fun a f=>if g == 0 && f == 0 then a else e9 a (b9 (bj b h c i p (g,f)))) e) (0,0)
private lemma cc {α β:Type} (toR:β->R_) (step:β->α->β) (g:α->R_) (c:∀ u a,toR (step u a)=toR u+g a):∀ (l:List α) (b:β),toR (l.foldl step b)=toR b+(l.map g).sum
 | [],_=>by simp
 | a :: t,b=>by simp only[List.foldl_cons,List.map_cons,List.sum_cons,cc toR step g c,c];ring
private lemma ee (d:Y) (i:B_) (e:Y) (j:B_) (p:Y):256*a7 (o d.1 d.2 i*o e.1 e.2 j*ak) p=bd (cb d i e j p):=by
 let U:=o d.1 d.2 i*o e.1 e.2 j*ak
 have c:∀ q:Y,256*(if q=(0,0) then (0:R_) else (a8 U p q)^4)=if q.1 == 0 && q.2 == 0 then 0 else bd (b9 (bj d i e j p q)):=fun ⟨b,a⟩=>by
   have g:((b,a)=(0,0))↔(b == 0 && a == 0)=true:=by simp[Prod.ext_iff]
   by_cases k:(b,a)=(0,0)
   · rw[iP k,iP (g.mp k),mul_zero]
   · rw[iN k,iN (mt g.mpr k),<- ea,<- dk];ring
 have f:∀ (u:Z_×Z_) (b:F8),bd (b4.foldl (fun h a=>if b == 0 && a == 0 then h else e9 h (b9 (bj d i e j p (b,a)))) u)=bd u+∑ a:F8,256*(if (b,a)=(0,0) then (0:R_) else (a8 U p (b,a))^4):=by
   intro u b;rw[cc bd _ (fun a=>if b == 0 && a == 0 then (0:R_) else bd (b9 (bj d i e j p (b,a)))) (fun v a=>by split_ifs;ring;rw[eO]),<- bC]
   congr 1;exact sC rfl fun a _=>(c (b,a)).symm
 unfold cb;change 256*a7 U p=_;rw[cc bd _ _ f,d5,zero_add];unfold a7;rw[mSu,sP,bS _ (dp _ _ _ _)];symm;refine Finset.sum_subset (Finset.subset_univ _) fun b _ hq1=>?_;rw[List.mem_toFinset,cX] at hq1;push_neg at hq1
 refine Finset.sum_eq_zero fun a _=>?_
 rw[c (b,a)];split_ifs;rfl;rw[cl d i e j p (b,a) (Ne.symm hq1.1) (Ne.symm hq1.2.1) (Ne.symm hq1.2.2.1) (Ne.symm hq1.2.2.2)];simp[b9,d5]
private def an (f:F8->F8->N_):N_:=
 b4.foldl (fun b d=>b4.foldl (fun a c=>a+f d c) b) 0
private lemma bH (f:F8->F8->N_):(∑ e:F8,∑ d:F8,f e d)=an f:=by
 unfold an
 have j:∀ (l:List (F8)) (g:F8->N_) (b:N_),l.foldl (fun c x=>c+g x) b=b+(l.map g).sum:=by
   intro l g;induction l with
   | nil=>intro b;simp
   | cons a t ih=>intro b;simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih];exact Nat.add_assoc _ _ _
 have i:∀ (l:List (F8)) (b:N_),l.foldl (fun c e=>b4.foldl (fun h d=>h+f e d) c) b=b+(l.map (fun e=>(b4.map (fun d=>f e d)).sum)).sum:=by
   intro l;induction l with
   | nil=>intro b;simp
   | cons a t ih=>
     intro b;rw[List.foldl_cons,ih,j,List.map_cons,List.sum_cons];exact Nat.add_assoc _ _ _
 rw[i,zero_add];simp[Fin.sum_univ_eight,b4,add_assoc]
private lemma ci (f:Y) (i:B_) (g:Y) (j:B_) (d:F8->F8->N_) (e:∀ c b:F8,(c,b)≠(0,0)->cb f i g j (c,b)=(32*(d c b:Z_),0)) (a:F8->F8->B_) (q:a 0 0=false):8*(∑ p:Y,if a p.1 p.2=true then a7 (o f.1 f.2 i*o g.1 g.2 j*ak) p else 0)=(an (fun c b=>if a c b then d c b else 0):R_):=by
 rw[<- bH,mSu,sP];push_cast
 refine sC rfl fun c _=>sC rfl fun b _=>?_
 cases m:a c b
 · simp
 · have k:(c,b)≠(0,0):=by
     intro h;rcases Prod.mk.inj h with ⟨rfl,rfl⟩;rw[q] at m;cases m
   simp only[↓reduceIte];have l:=ee f i g j (c,b);rw[e c b k] at l;simp only[bd,iCM,iCO,iCC,iC0,zero_mul,add_zero] at l;linarith
private lemma cZ (g:Y) (j:B_) (i:Y) (k:B_) (e:F8->F8->N_) (f:∀ d c:F8,(d,c)≠(0,0)->cb g j i k (d,c)=(32*(e d c:Z_),0)):8*bM (o g.1 g.2 j*o i.1 i.2 k*ak)=(an (fun d c=>if !(d == 0 && c == 0) then e d c else 0):R_):=by
 have h:=ci g j i k e f (fun a b=>!(a == 0 && b == 0)) rfl;rw[<- h];apply cA (8*·);unfold bM
 refine sC rfl fun p _=>?_
 rcases p with ⟨d,c⟩
 by_cases l:(d,c)=(0,0)
 · rcases Prod.mk.inj l with ⟨rfl,rfl⟩;simp
 · have m:(!(d == 0 && c == 0))=true:=by
     cases r:d == 0<;>cases q:c == 0<;>simp_all
   simp[l,m]
private def cd (a b:F8):N_:=
 if a == 0 then
   if b == 0 then 0 else if (b.val &&& 1) == 1 then 2 else 8
 else if a == 1 || a == 4 || a == 5 then 2
 else 1
private lemma cx (c:B_):∀ b a:F8,(b,a)≠(0,0)->cb (1,2) c (1,0) false (b,a)=(32*(cd b a:Z_),0):=by revert c;decide
private lemma dM:an (fun b a=>if !(b == 0 && a == 0) then cd b a else 0)=112:=by decide
private lemma dD:∀ a3 b3:F8,an (fun b a=>if E a3 b3 b a then cd b a else 0)<=80:=by decide
private def bP (a b:F8):N_:=
 if a == 0 then (if b == 0 then 0 else 8)
 else if a == 3 || a == 4 || a == 7 then 2
 else 1
private lemma cP (c:B_):∀ b a:F8,(b,a)≠(0,0)->cb (0,2) c (0,1) false (b,a)=(32*(bP b a:Z_),0):=by revert c;decide
private lemma dY:an (fun b a=>if !(b == 0 && a == 0) then bP b a else 0)=136:=by decide
private lemma dC:∀ b3:F8,an (fun b a=>if E 0 b3 b a then bP b a else 0)<=48:=by decide
private def dZ (a b:F8):Z_:=
 b4.foldl (fun c d=>if a == 0 && d == 0 then c else c+(ba a b a d)^4) 0
private lemma dS:∀ a b:F8,(a,b)≠(0,0)->dZ a b=if a=0 then 16 else 4:=by decide
private lemma dT:bM ak=21:=by
 have r:∀ p:Y,p≠(0,0)->16*a7 ak p=if p.1=0 then 16 else 4:=by
   rintro ⟨a,b⟩ f;unfold a7;rw[mSu,sP,sE a]
   · have e:∀ c:F8,16*(if (a,c)=(0,0) then (0:R_) else (a8 ak (a,b) (a,c))^4) =
         if a == 0 && c == 0 then (0:R_) else (((ba a b a c)^4:Z_):R_):=fun c=>by
       have d:((a,c)=(0,0))↔(a == 0 && c == 0)=true:=by simp[Prod.ext_iff]
       by_cases k:(a,c)=(0,0)
       · rw[iP k,iP (d.mp k),mul_zero]
       · rw[iN k,iN (mt d.mpr k)]
         have i:=cW (a,b) (a,c);dsimp only at i;push_cast;rw[<- i];ring
     simp only[e,bC];have q:=cc (fun z:Z_=>(z:R_))
       (fun j c=>if a == 0 && c == 0 then j else j+(ba a b a c)^4)
       (fun c=>if a == 0 && c == 0 then (0:R_) else (((ba a b a c)^4:Z_):R_))
       (fun u c=>by split_ifs;ring;push_cast;ring) b4 0
     simp only[iC0,zero_add] at q;rw[<- q];change ((dZ a b:Z_):R_)=_;rw[dS a b f];split_ifs<;>norm_num
   · intro l _ hq1;refine Finset.sum_eq_zero fun c _=>?_
     split_ifs;simp;have i:=cW (a,b) (l,c);rw[c0 a b l c (Ne.symm hq1)] at i
     have s:a8 ak (a,b) (l,c)=0:=by simp at i;linarith
     rw[s];norm_num
   · intro h;exact absurd (sU _) h
 have t:4*bM ak=84:=by
   unfold bM;rw[mSu,sP]
   have g:(∑ a:F8,∑ b:F8,4*(if (a,b)=(0,0) then (0:R_) else a7 ak (a,b)))=(an (fun a b=>if (a,b)=(0,0) then 0 else if a=0 then 4 else 1):R_):=by
     rw[<- bH];push_cast
     refine sC rfl fun a _=>sC rfl fun b _=>?_
     by_cases f:(a,b)=(0,0)
     · simp[f]
     · rw[iN f,iN f];have m:=r (a,b) f;split_ifs at m ⊢<;>linarith
   rw[g,show an (fun a b=>if (a,b)=(0,0) then 0 else if a=0 then 4 else 1)=84 by decide]
   norm_num
 linarith
private def bz (r:Y) (s:B_) (p:Y):Z_:=
 let c:=cV p.1 (n r.1 p.1) p.1 p.1
 c.foldl (fun b e=>b4.foldl (fun a d=>if e == 0 && d == 0 then a else a+(b9 (ah r s p (e,d))).1) b) 0
private def bU (a b:F8):N_:=
 if a == 0 then (if b == 0 then 0 else 16)
 else if (a.val &&& 1) == 1 then 2 else 4
private def aK (b a:F8):N_:=
 if b == 0 then (if a == 0 then 0 else if (a.val &&& 1) == 1 then 5 else 16)
 else if b == 1 then (if (a.val &&& 1) == 1 then 5 else 4)
 else if (a.val &&& 1) == 1 then 2 else 4
private lemma cR (s:B_):∀ b a:F8,(b,a)≠(0,0)->bz (0,1) s (b,a)=4*(bU b a:Z_):=by revert s;decide
private lemma bF (s:B_):∀ b a:F8,(b,a)≠(0,0)->bz (1,0) s (b,a)=4*(aK b a:Z_):=by revert s;decide
private lemma dh:an (fun b a=>if !(b == 0 && a == 0) then bU b a else 0)<=272/\an (fun b a=>if !(b == 0 && a == 0) then aK b a else 0)<=272:=by decide
private lemma ef (r:Y) (s:B_) (p:Y):64*a7 (o r.1 r.2 s*ak) p=(bz r s p:R_):=by
 have h:∀ q:Y,(b9 (ah r s p q)).2=0:=fun q=>by
   unfold ah;split_ifs<;>simp[b9]
 have c:∀ q:Y,64*(if q=(0,0) then (0:R_) else (a8 (o r.1 r.2 s*ak) p q)^4)=if q.1 == 0 && q.2 == 0 then 0 else (((b9 (ah r s p q)).1:Z_):R_):=fun ⟨b,a⟩=>by
   have e:((b,a)=(0,0))↔(b == 0 && a == 0)=true:=by simp[Prod.ext_iff]
   by_cases i:(b,a)=(0,0)
   · rw[iP i,iP (e.mp i),mul_zero]
   · rw[iN i,iN (mt e.mpr i)]
     have j:(2*r2_)^4=64:=by rw[show (2*r2_)^4=16*(r2_^2)^2 by ring,aN];norm_num
     have g:(bd (ah r s p (b,a)))^4=(((b9 (ah r s p (b,a))).1:Z_):R_):=by rw[ea,bd,h (b,a)];simp
     rw[<- g,<- bQ,mul_pow,j]
 have d:∀ (u:Z_) (b:F8),((b4.foldl (fun f a=>if b == 0 && a == 0 then f else f+(b9 (ah r s p (b,a))).1) u:Z_):R_)=(u:R_)+∑ a:F8,64*(if (b,a)=(0,0) then (0:R_) else (a8 (o r.1 r.2 s*ak) p (b,a))^4):=by
   intro u b;rw[cc (fun z:Z_=>(z:R_)) _ (fun a=>if b == 0 && a == 0 then (0:R_) else (((b9 (ah r s p (b,a))).1:Z_):R_)) (fun v a=>by split_ifs;ring;push_cast;ring),<- bC]
   congr 1;exact sC rfl fun a _=>(c (b,a)).symm
 unfold bz;rw[cc (fun z:Z_=>(z:R_)) _ _ d];simp only[iC0,zero_add];unfold a7;rw[mSu,sP,bS _ (dp _ _ _ _)];symm;refine Finset.sum_subset (Finset.subset_univ _) fun b _ hq1=>?_;rw[List.mem_toFinset,cX] at hq1;push_neg at hq1
 refine Finset.sum_eq_zero fun a _=>?_
 rw[c (b,a)];split_ifs;rfl;rw[aB r s p (b,a) (Ne.symm hq1.1) (Ne.symm hq1.2.1)];simp[b9]
private lemma cN (r:Y) (s:B_) (d:F8->F8->N_) (e:∀ c b:F8,(c,b)≠(0,0)->bz r s (c,b)=4*(d c b:Z_)) (a:F8->F8->B_) (j:a 0 0=false):16*(∑ p:Y,if a p.1 p.2=true then a7 (o r.1 r.2 s*ak) p else 0)=(an (fun c b=>if a c b then d c b else 0):R_):=by
 rw[<- bH,mSu,sP];push_cast
 refine sC rfl fun c _=>sC rfl fun b _=>?_
 cases g:a c b
 · simp
 · have i:(c,b)≠(0,0):=fun h=>by rcases Prod.mk.inj h with ⟨rfl,rfl⟩;rw[j] at g;cases g
   simp only[↓reduceIte];have f:=ef r s (c,b);rw[e c b i] at f;push_cast at f;linarith
private lemma d0 (r:Y) (s:B_) (e:F8->F8->N_) (f:∀ d c:F8,(d,c)≠(0,0)->bz r s (d,c)=4*(e d c:Z_)):16*bM (o r.1 r.2 s*ak)=(an (fun d c=>if !(d == 0 && c == 0) then e d c else 0):R_):=by
 rw[<- cN r s e f (fun a b=>!(a == 0 && b == 0)) rfl];apply cA (16*·);unfold bM
 refine sC rfl fun ⟨d,c⟩ _=>?_
 by_cases g:(d,c)=(0,0)
 · rcases Prod.mk.inj g with ⟨rfl,rfl⟩;simp
 · have h:(!(d == 0 && c == 0))=true:=by cases j:d == 0<;>cases i:c == 0<;>simp_all
   simp[g,h]
private lemma ck (c:Y) (j:c≠(0,0)) (i:B_):bM (o c.1 c.2 i*ak)<=25:=by
 refine (ev (cm c) c i).elim fun s1' hF=>?_
 rw[hF]
 have a:∀ (r:Y) (s:B_) (b:F8->F8->N_),(∀ e d:F8,(e,d)≠(0,0)->bz r s (e,d)=4*(b e d:Z_))->an (fun e d=>if !(e == 0 && d == 0) then b e d else 0)<=272->bM (o r.1 r.2 s*ak)<=25:=fun r s b htbl hsum_le=>by
   have f:16*bM (o r.1 r.2 s*ak)<=272:=by rw[d0 r s b htbl];exact_mod_cast hsum_le
   exact (fun (x:R_) (h:16*x<=272)=>by linarith) _ f
 rcases dO c j with g | h10
 · rw[g];exact a (0,1) s1' bU (cR s1') dh.1
 · rw[h10];exact a (1,0) s1' aK (bF s1') dh.2
private lemma ar (a:Y) (b:B_) (p q:Y) (h:ah a b p q=(0,0)):a8 (o a.1 a.2 b*ak) p q=0:=by have c:=bQ a b p q;rw[h,d5] at c;exact (mul_eq_zero.mp c).resolve_left (mul_ne_zero (by norm_num) bo)
private lemma aX (b c:Y) (e:B_) (g:c.1≠0) (f:c.1≠b.1):∀ p q:Y,E c.1 c.2 p.1 p.2=true->q≠(0,0)->a8 (o b.1 b.2 e*ak) p q=0\/a8 (o b.1 b.2 e*ak) (n c.1 p.1,n c.2 p.2) q=0:=by
 intro p q _ _
 by_cases a:q.1=p.1\/q.1=n b.1 p.1
 · right;apply ar;apply aB
   · intro d;rcases a with a | a
     · exact g ((au b.1 c.1 p.1).1 (d.trans a).symm)
     · exact f ((au b.1 c.1 p.1).2.1 (d.trans a).symm).symm
   · intro d;rcases a with a | a
     · exact f ((au b.1 c.1 p.1).2.2.1 (d.trans a).symm).symm
     · exact g ((au b.1 c.1 p.1).2.2.2 (d.trans a).symm)
 · push_neg at a
   left;apply ar;exact aB b e p q (Ne.symm a.1) (Ne.symm a.2)
private def bh (b a d c:F8):B_:=
 (ba b a d c == 0) &&
   (E 1 0 b a == false || ba (n 1 b) a d c == 0)
private lemma aT (c:B_) (p q:Y) (h:bh p.1 p.2 q.1 q.2=true):ah (1,0) c p q=(0,0):=by
 simp only[bh,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h;unfold ah;dsimp only
 by_cases b:E 1 0 p.1 p.2=false
 · rw[iP b];simp[h.1]
 · rw[iN b]
   rcases h.2 with a | d
   · exact absurd a b
   · simp[h.1,d,aC]
private lemma dg (a:Y) (e:a=(0,1)\/a=(0,2)\/a=(1,1)):∀ b c d:F8,E a.1 a.2 b c=true->(bh b c b d=true\/bh (n a.1 b) (n a.2 c) b d=true)/\(bh b c (n 1 b) d=true\/bh (n a.1 b) (n a.2 c) (n 1 b) d=true):=by rcases e with rfl | rfl | rfl<;>decide
private lemma bq (b:Y) (c:b=(0,1)\/b=(0,2)\/b=(1,1)) (a:B_):∀ p q:Y,E b.1 b.2 p.1 p.2=true->q≠(0,0)->a8 (o 1 0 a*ak) p q=0\/a8 (o 1 0 a*ak) (n b.1 p.1,n b.2 p.2) q=0:=by
 intro p q hp _;rcases p with ⟨g,j⟩;rcases q with ⟨f,i⟩
 by_cases e:f=g
 · subst e
   rcases (dg b c f j i hp).1 with h | h
   · left;exact ar (1,0) a _ _ (aT a _ _ h)
   · right;exact ar (1,0) a _ _ (aT a _ _ h)
 · by_cases d:f=n 1 g
   · subst d
     rcases (dg b c g j i hp).2 with h | h
     · left;exact ar (1,0) a _ _ (aT a _ _ h)
     · right;exact ar (1,0) a _ _ (aT a _ _ h)
   · left;exact ar (1,0) a _ _
       (aB (1,0) a (g,j) (f,i) (Ne.symm e) (Ne.symm d))
private lemma aQ:(2*an (fun b a=>if !(b == 0 && a == 0) then bU b a else 0)<=400+an (fun b a=>if E 1 0 b a then bU b a else 0))/\(2*an (fun b a=>if !(b == 0 && a == 0) then bU b a else 0)<=400+an (fun b a=>if E 2 0 b a then bU b a else 0))/\(2*an (fun b a=>if !(b == 0 && a == 0) then aK b a else 0)<=400+an (fun b a=>if E 0 1 b a then aK b a else 0))/\(2*an (fun b a=>if !(b == 0 && a == 0) then aK b a else 0)<=400+an (fun b a=>if E 0 2 b a then aK b a else 0))/\(2*an (fun b a=>if !(b == 0 && a == 0) then aK b a else 0)<=
        400+an (fun b a=>if E 1 1 b a then aK b a else 0))/\
   (2*an (fun b a=>if !(b == 0 && a == 0) then aK b a else 0)<=400+an (fun b a=>if E 2 0 b a then aK b a else 0))/\
   (2*an (fun b a=>if !(b == 0 && a == 0) then aK b a else 0)<=400+an (fun b a=>if E 2 1 b a then aK b a else 0)):=by
 decide
private lemma aW (e c t:Y) (i s w:B_) (d:F8->F8->N_) (k:∀ g f:F8,(g,f)≠(0,0)->bz e i (g,f)=4*(d g f:Z_)) (l:∀ p q:Y,E c.1 c.2 p.1 p.2=true->q≠(0,0)->a8 (o e.1 e.2 i*ak) p q=0\/a8 (o e.1 e.2 i*ak) (n c.1 p.1,n c.2 p.2) q=0) (m:2*an (fun g f=>if !(g == 0 && f == 0) then d g f else 0)<=400+an (fun g f=>if E c.1 c.2 g f then d g f else 0)):bM (o t.1 t.2 w*o c.1 c.2 s*o e.1 e.2 i*ak)<=25/\bM (o c.1 c.2 s*o e.1 e.2 i*ak)<=25:=by
 have v:=d0 e i d k;have j:=cN e i d k (fun a b=>E c.1 c.2 a b) (aA c.1 c.2);have u:=c5 c.1 c.2 s (o e.1 e.2 i*ak) l
 have h:(2*(an (fun g f=>if !(g == 0 && f == 0) then d g f else 0):R_)<=400+(an (fun g f=>if E c.1 c.2 g f then d g f else 0):R_)):=by exact_mod_cast m
 have r:=dG t.1 t.2 w (o c.1 c.2 s*(o e.1 e.2 i*ak));rw[<- v,<- j] at h;simp only[mA];exact (fun (f1 x f2 f3:R_) (_:2*f2=2*f1-x) (_:2*(16*f1)<=400+16*x) (_:f3<=2*f2)=>⟨by linarith,by linarith⟩) _ _ _ _ u h r
private lemma d3 (c:Y) (d g:B_):bM (o c.1 c.2 g*o 1 2 d*o 1 0 false*ak)<=25/\bM (o 1 2 d*o 1 0 false*ak)<=25:=by
 have h:8*bM (o 1 2 d*o 1 0 false*ak)=112:=by rw[cZ (1,2) d (1,0) false cd (cx d),dM];norm_num
 have f:8*(∑ p:Y,if E c.1 c.2 p.1 p.2=true then a7 (o 1 2 d*o 1 0 false*ak) p else 0)<=80:=by
   have j:E c.1 c.2 0 0=false:=aA c.1 c.2;rw[ci (1,2) d (1,0) false cd (cx d) (fun a b=>E c.1 c.2 a b) j]
   exact_mod_cast dD c.1 c.2
 have i:=cu c.1 c.2 g (o 1 2 d*o 1 0 false*ak)
 have e:o c.1 c.2 g*o 1 2 d*o 1 0 false*ak=o c.1 c.2 g*(o 1 2 d*o 1 0 false*ak):=by simp only[mA]
 rw[e]
 have arith:∀ f2 a3 f3:R_,8*f2=112->8*a3<=80->f3<=f2+a3->f3<=25/\f2<=25:=by intro _ _ _ _ _ _;exact ⟨by linarith,by linarith⟩
 exact arith _ _ _ h f i
private lemma ds (c:Y) (d l:B_):bM (o c.1 c.2 l*o 0 2 d*o 0 1 false*ak)<=25/\bM (o 0 2 d*o 0 1 false*ak)<=25:=by
 have k:8*bM (o 0 2 d*o 0 1 false*ak)=136:=by rw[cZ (0,2) d (0,1) false bP (cP d),dY];norm_num
 have g:o c.1 c.2 l*o 0 2 d*o 0 1 false*ak=o c.1 c.2 l*(o 0 2 d*o 0 1 false*ak):=by simp only[mA]
 rw[g]
 have v:bM (o c.1 c.2 l*(o 0 2 d*o 0 1 false*ak))<=25:=by
   by_cases m:c.1=0
   · have j:8*(∑ p:Y,if E c.1 c.2 p.1 p.2=true then a7 (o 0 2 d*o 0 1 false*ak) p else 0)<=48:=by
       rw[ci (0,2) d (0,1) false bP (cP d) (fun a b=>E c.1 c.2 a b) (aA c.1 c.2),m]
       exact_mod_cast dC c.2
     have s:=cu c.1 c.2 l (o 0 2 d*o 0 1 false*ak)
     have arith:∀ f2 a3 f3:R_,8*f2=136->8*a3<=48->f3<=f2+a3->f3<=25:=by intros;linarith
     exact arith _ _ _ k j s
   · have f:∀ p q:Y,p.1≠q.1->a8 (o 0 2 d*o 0 1 false*ak) p q=0:=by
       intro p q e;have h:=dk (0,2) d (0,1) false p q;have x:bj (0,2) d (0,1) false p q=(0,0):=
         cl (0,2) d (0,1) false p q e
           (by simpa [aC] using e)
           (by simpa [aC] using e)
           (by simpa [aC] using e)
       rw[x,d5] at h;linarith
     have i:∀ p q:Y,E c.1 c.2 p.1 p.2=true->q≠(0,0)->a8 (o 0 2 d*o 0 1 false*ak) p q=0\/a8 (o 0 2 d*o 0 1 false*ak) (n c.1 p.1,n c.2 p.2) q=0:=by
       intro p q _ _
       by_cases e:p.1=q.1
       · right;apply f;intro u
         have h:=cA (fun z=>n z p.1) (u.trans e.symm);rw[ay,aH] at h;exact m h
       · left;exact f p q e
     have t:=c5 c.1 c.2 l (o 0 2 d*o 0 1 false*ak) i;have r:0<=∑ p:Y,if E c.1 c.2 p.1 p.2=true then a7 (o 0 2 d*o 0 1 false*ak) p else 0:=
       Finset.sum_nonneg fun p _=>by split_ifs;exact dI _ _;exact le_refl 0
     have arith:∀ f2 a3 f3:R_,8*f2=136->0<=a3->2*f3=2*f2-a3->f3<=25:=by intros;linarith
     exact arith _ _ _ k r t
 have w:bM (o 0 2 d*o 0 1 false*ak)<=25:=by
   have arith:∀ f2:R_,8*f2=136->f2<=25:=by intros;linarith
   exact arith _ k
 exact ⟨v,w⟩
private lemma dr (g f b:Y) (e:cC g f=true) (a c d:B_):bM (o b.1 b.2 d*o f.1 f.2 c*o g.1 g.2 a*ak)<=25/\bM (o f.1 f.2 c*o g.1 g.2 a*ak)<=25:=by
 simp only[cC,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e;rcases e with ⟨rfl,(rfl | rfl) | rfl⟩ | ⟨rfl,((((rfl | rfl) | rfl) | rfl) | rfl) | rfl⟩
 · cases a
   · exact ds b c d
   · rw[e6,e7]
     have i:D 0 1=false:=by decide
     have h:D 0 2=false:=by decide
     simp only[i,h,Bool.xor_false,Bool.not_true];exact ds b (!c) (!(xor d (D b.1 b.2)))
 · exact aW (0,1) (1,0) b a c d bU (cR a)
     (aX (0,1) (1,0) a (by decide) (by decide)) aQ.1
 · exact aW (0,1) (2,0) b a c d bU (cR a)
     (aX (0,1) (2,0) a (by decide) (by decide)) aQ.2.1
 · exact aW (1,0) (0,1) b a c d aK (bF a)
     (bq (0,1) (Or.inl rfl) a) aQ.2.2.1
 · exact aW (1,0) (0,2) b a c d aK (bF a)
     (bq (0,2) (Or.inr (Or.inl rfl)) a) aQ.2.2.2.1
 · exact aW (1,0) (1,1) b a c d aK (bF a)
     (bq (1,1) (Or.inr (Or.inr rfl)) a) aQ.2.2.2.2.1
 · cases a
   · exact d3 b c d
   · rw[eC 1,eD 1]
     have j:D 1 1=true:=by decide
     simp only[j,Bool.xor_true,Bool.not_true];exact d3 b (!c) _
 · exact aW (1,0) (2,0) b a c d aK (bF a)
     (aX (1,0) (2,0) a (by decide) (by decide)) aQ.2.2.2.2.2.1
 · exact aW (1,0) (2,1) b a c d aK (bF a)
     (aX (1,0) (2,1) a (by decide) (by decide)) aQ.2.2.2.2.2.2
private lemma ew (L:List (Y×B_)) (g:L.length<=3) (d:∀ x ∈ L,x.1≠(0,0)):bM (aa L*ak)<=25:=by
 match L with
 | []=>rw[aa,List.map_nil,List.prod_nil,oM,dT];norm_num
 | [a]=>
   rw[aa,List.map_cons,List.map_nil,lP,List.prod_nil,mO1];exact ck a.1 (d a List.mem_cons_self) a.2
 | [c,a]=>
   simp only[aa,List.map_cons,List.map_nil,lP,List.prod_nil,mO1]
   have l:=d a (by simp);have k:=d c (by simp)
   by_cases e:a.1=c.1
   · rw[<- e,c8];split_ifs
     · rw[cr _ _ (bp a.1.1 a.1.2 c.2),dT];norm_num
     · rw[sM,oM,c3 w_ ab,dT];norm_num
   · rcases eu (cs a.1 c.1) a.1 c.1 a.2 c.2 with ⟨s1',s2',j⟩;rw[j];exact (dr _ _ (0,1) (dq a.1 c.1 l k e) s1' s2' false).2
 | [b,c,a]=>
   simp only[aa,List.map_cons,List.map_nil,lP,List.prod_nil,mO1]
   have l:=d a (by simp);have k:=d c (by simp);have p:=d b (by simp)
   by_cases e:a.1=c.1
   · rw[mA (o b.1.1 b.1.2 b.2),<- e,c8];split_ifs
     · let S:=bN (V a.1.1 a.1.2 c.2)
       have i:=bp a.1.1 a.1.2 c.2;rcases cO (aS i) b.1 p b.2 with ⟨p',s',h,m⟩;rw[mCC] at m
       have f:o b.1.1 b.1.2 b.2*S=S*o p'.1 p'.2 s':=by rw[<- m,<- mA,<- mA,i.1,oM]
       rw[<- mA,show o b.1.1 b.1.2 b.2*S=S*o p'.1 p'.2 s' from f,mA S,cr S _ i];exact ck p' h s'
     · rw[sM,oM,mS,c3 w_ ab];exact ck b.1 p b.2
   · rcases et (cs a.1 c.1) a.1 c.1 b.1 a.2 c.2 b.2 with ⟨s1',s2',s3',j⟩;rw[<- mA (o b.1.1 b.1.2 b.2),j];exact (dr _ _ _ (dq a.1 c.1 l k e) s1' s2' s3').1
 | _ :: _ :: _ :: _ :: _=>simp at g;omega
private lemma dA (L:List (Y×B_)):aa L*(aa L)ᴴ=1/\(aa L)ᴴ*aa L=1:=by
 induction L with
 | nil=>simp[aa]
 | cons x tl ih=>
   simp only[aa,List.map_cons,lP,mCM] at ih ⊢;have a:o x.1.1 x.1.2 x.2*(o x.1.1 x.1.2 x.2)ᴴ=1/\(o x.1.1 x.1.2 x.2)ᴴ*o x.1.1 x.1.2 x.2=1:=
     cH (aU x.1.1 x.1.2 x.2) (bA x.1.1 x.1.2 x.2)
   exact ⟨by rw[mA,<- mA (List.map _ tl).prod,ih.1,oM];exact a.1,
          by rw[mA,<- mA (o _ _ _)ᴴ,a.2,oM];exact ih.2⟩
private lemma cK (L:List (Y×B_)):∃ β:C_,β*star β=1/\(aa L)ᴴ=β•aa (L.reverse.map (fun x=>(x.1,!x.2))):=by
 induction L with
 | nil=>exact ⟨1,by simp,by simp[aa]⟩
 | cons x tl ih=>
   rcases ih with ⟨β,hβ,a⟩
   refine ⟨β*star omega,?_,?_⟩
   · rw[star_mul',star_star];rw[show β*star w_*(star β*omega)=(β*star β)*(w_*star omega) by ring,hβ,ab,mO1]
   · simp only[aa,List.map_cons,lP,mCM,List.reverse_cons,List.map_append,List.prod_append,List.map_nil,List.prod_nil,mO1] at a ⊢;rw[a,du];simp only[sM,mS,sS,mul_comm (star omega) β]
private lemma dj (a:F8):ax (ad a 0):=by
 refine ⟨by rw[be,bJ],by rw[be,bJ],?_⟩
 intro P hP;rcases (aI P).mp hP with ⟨c,d,s,rfl⟩
 refine ⟨V c d (xor s (D a d)),aj c d _,?_⟩
 by_cases f:D a d=false
 · have b:E a 0 c d=false:=by simp[E,a9,f]
   simp[f,J,sM,aG b]
 · have e:D a d=true:=by cases h:D a d<;>simp_all
   have b:E a 0 c d=true:=by simp[E,a9,e]
   rw[e,J c d s,J c d (xor s true),mS,az b,smul_neg,sM,<- neg_smul];congr 1;cases s<;>simp
private lemma es (b:B3):ad (W b) 0*(mDi fun e:B3=>if e=b then (-1:C_) else 1)*(ad (W b) 0)ᴴ=ak:=by
 rw[be];set a:=W b;ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mMA,ak,mD];rw[sE (N (n j a))]
 · rw[sE (N (n j a))]
   · simp only[a5,aJ,a9,bFT,↓reduceIte,mO1,ay]
     have l:(N (n j a)=b)↔(j=0):=by rw[<- O b,al];change (n j a=a)↔(j=0);exact ⟨fun h=>(au 0 j a).1 h.symm,fun h=>by subst h;exact aC a⟩
     have k:(N i=N j)↔(i=j):=al i j
     have g:(N i=0)↔(i=0):=by rw[<- cF,al]
     by_cases c:i=j
     · subst c;simp[l,g]
     · simp[c,k]
   · intro z _ hz;simp[hz]
   · intro h;exact absurd (sU _) h
 · intro z _ hz
   rw[<- O z,a5]
   have d:W z≠n j a:=fun f=>hz (by rw[<- f,O])
   simp[d]
 · intro h;exact absurd (sU _) h
private lemma er (a:F8) (p:Y) (s:B_):ad a 0*o p.1 p.2 s*(ad a 0)ᴴ=o p.1 p.2 (xor s (D a p.2)):=by
 rw[be];simp only[o,aL,mAd,aM,mS,sM,mO1,bJ];congr 2
 by_cases d:D a p.2=false
 · have b:E a 0 p.1 p.2=false:=by simp[E,a9,d]
   rw[J,mS,sM,aG b,mA,bJ,mO1,d,Bool.xor_false,J]
 · have c:D a p.2=true:=by cases h:D a p.2<;>simp_all
   have b:E a 0 p.1 p.2=true:=by simp[E,a9,c]
   rw[J,mS,sM,az b,mNM,mA,bJ,mO1,c,smul_neg,J,<- neg_smul];congr 1;cases s<;>simp
private lemma dN (a:F8) (L:List (Y×B_)):ad a 0*aa L*(ad a 0)ᴴ=aa (L.map (fun x=>(x.1,xor x.2 (D a x.1.2)))):=by
 induction L with
 | nil=>simp[aa,be,bJ]
 | cons x tl ih=>
   simp only[aa,List.map_cons,lP] at ih ⊢;rw[am (dj a),er,ih]
private lemma e4 (c t:F3) (a:c≠t) (i j:F8):((N i c=0/\i=j)\/(N i c=1/\(∀ k:F3,k≠t->N i k=N j k)/\N i t≠N j t))↔(N i=af c t (N j)):=by revert c t a i j;decide
private lemma cQ:ax (1:O3):=
 ⟨by simp,by simp,fun P a=>⟨P,a,by simp⟩⟩
private lemma eh {α:C_} {C:O3} (hα:α*star α=1) (b:ax C):ax (α•C):=
 ⟨by rw[mCS,sM,mS,sS,hα,oS,b.1],
  by rw[mCS,sM,mS,sS,mul_comm (star α),hα,oS,b.2.1],
  fun P hP=>by rcases b.2.2 P hP with ⟨Q,c,a⟩;exact ⟨Q,c,by rw[sM,mS,a]⟩⟩
private lemma ez (q:F3):bN (V 0 (ag q) false)=a6 (.S q):=by
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[bN,a6,J,mAA,mSA,m1,mD,a5,al,bs,aF,a9,bFT,↓reduceIte,oS,oM,sE1]
 by_cases a:i=j
 · subst a;rw[iP rfl,iP rfl,iP rfl]
   cases D (ag q) i<;>simp<;>ring
 · simp[a]
private lemma eI (q:F3):Gate.mat (.X q)=ad (ag q) 0:=by
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[Gate.mat,onQubit,mO,a5,aJ,a9,bFT,↓reduceIte,oM,cv]
 have c:∀ a b:Fin 2,matX a b=if a≠b then 1 else 0:=by intro a b;fin_cases a<;>fin_cases b<;>simp[matX]
 by_cases d:i=n j (ag q)
 · subst d;rw[iP (Or.inr rfl),iP rfl,c,iP (bG q j)]
 · rw[iN d]
   by_cases e:i=j
   · subst e;rw[iP (Or.inl rfl),c];simp
   · rw[iN (by tauto)]
private lemma bn (q:F3) (M:Matrix (Fin 2) (Fin 2) C_) (f:C_) (e:∀ a b:Fin 2,M a b=if a=b then (if a=1 then f else 1) else 0):onQubit q M=mDi (fun x:B3=>if x q=1 then f else 1):=by
 ext x y;simp only[onQubit,mO,mD]
 by_cases c:x=y
 · subst c;simp[e]
 · rw[iN c];split_ifs with i
   · have d:x q≠y q:=fun g=>c (funext fun j=>if h:j=q then h ▸ g else i j h);rw[e,iN d]
   · rfl
private lemma eH (q:F3):Gate.mat (.Z q)=ad 0 (ag q):=by
 rw[Gate.mat,bn q matZ (-1) (by intro a b;fin_cases a<;>fin_cases b<;>simp[matZ])]
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mD,a5,al,bs,aF,a9,bFT,↓reduceIte,oM]
 by_cases c:i=j
 · subst c;cases D (ag q) i<;>simp
 · simp[c]
private lemma eK (q:F3):Gate.mat (.S q)=a6 (.S q):=
 bn q matS I_ (by intro a b;fin_cases a<;>fin_cases b<;>simp[matS])
private lemma eo (q:F3):Gate.mat (.Sdg q)=(a6 (.S q))ᴴ:=by
 rw[Gate.mat,bn q matSdg (-I_) (by intro a b;fin_cases a<;>fin_cases b<;>simp[matSdg])]
 ext x y;simp only[a6,mCT,mD]
 by_cases c:x=y
 · subst c;by_cases h:x q=1<;>simp[h]
 · simp[c,Ne.symm c]
private lemma ej (c t:F3) (g:c≠t):Gate.mat (.CNOT c t)=a6 (.CNOT c t g):=by
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[Gate.mat,controlled,a6,mO,iN g,al]
 have r:∀ a b:Fin 2,matX a b=if a≠b then 1 else 0:=by intro a b;fin_cases a<;>fin_cases b<;>simp[matX]
 have d:=e4 c t g i j
 by_cases e:N i c=0
 · rw[iP e]
   have l:N i c≠1:=by rw[e];decide
   by_cases f:i=j
   · rw[iP f,iP (d.mp (Or.inl ⟨e,f⟩))]
   · rw[iN f,iN (fun h=>by rcases d.mpr h with ⟨_,w⟩ | ⟨w,_⟩;exact f w;exact l w)]
 · rw[iN e]
   have l:N i c=1:=by have:=(N i c).isLt;cases h:N i c with | mk v hv=>simp_all;omega
   by_cases p:∀ k:F3,k≠t->N i k=N j k
   · rw[iP p,r]
     by_cases m:N i t≠N j t
     · rw[iP m,iP (d.mp (Or.inr ⟨l,p,m⟩))]
     · rw[iN m,iN (fun h=>by rcases d.mpr h with ⟨u,_⟩ | ⟨_,_,q⟩;exact e u;exact m q)]
   · rw[iN p,iN (fun h=>by rcases d.mpr h with ⟨u,_⟩ | ⟨_,s,_⟩;exact e u;exact p s)]
private lemma eB (c t:F3) (i:c≠t):Gate.mat (.CZ c t)=a6 (.CZ c t i):=by
 ext x y;simp only[Gate.mat,controlled,a6,mO,mD,iN i]
 have g:∀ a b:Fin 2,matZ a b=if a=b then (if a=1 then -1 else 1) else 0:=by intro a b;fin_cases a<;>fin_cases b<;>simp[matZ]
 by_cases d:x=y
 · subst d
   by_cases f:x c=0
   · have e:x c≠1:=by rw[f];decide
     simp[f,e]
   · have e:x c=1:=by cases h:x c with | mk v hv=>simp_all;omega
     simp[f,e,g]
 · rw[iN d]
   by_cases f:x c=0
   · simp[f,d]
   · rw[iN f]
     by_cases l:∀ j:F3,j≠t->x j=y j
     · have k:x t≠y t:=fun m=>d (funext fun j=>if h:j=t then h ▸ m else l j h);rw[iP l,g,iN k];simp[d]
     · rw[iN l];simp[d]
private lemma eL (q:F3):Gate.mat (.H q)=(star omega)•(bN (V 0 (ag q) false)*bN (V (ag q) 0 false)*bN (V 0 (ag q) false)):=by
 rw[ez]
 have s:star w_*((1+I_)/2)=1/(r2_:C_):=by rw[c6];field_simp [aO];ring_nf;simp[Isq];ring
 have l:star w_*(I_*((1-I_)/2))=1/(r2_:C_):=by rw[c6];field_simp [aO];ring_nf;simp[Isq]
 have r:star w_*(I_*((1+I_)/2)*I_)=-1/(r2_:C_):=by rw[c6];field_simp [aO];ring_nf;simp[Isq];ring
 have k:∀ a b:Fin 2,matH a b=(if a=1/\b=1 then -1 else 1)/(r2_:C_):=by intro a b;fin_cases a<;>fin_cases b<;>simp[matH]
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[Gate.mat,onQubit,a6,mO,mSA,sE1,Matrix.mul_diagonal,Matrix.diagonal_mul,bN,J,mAA,m1,a5,al,cv,aJ,a9,bFT,↓reduceIte,oS,oM]
 by_cases c:i=j
 · subst c
   have f:i≠n i (ag q):=fun p=>bG q i (by rw[<- p])
   rw[iP (Or.inl rfl),iP rfl,iN f,k]
   by_cases g:N i q=1
   · simp only[g,and_self,↓reduceIte,mO1,mul_zero,add_zero];exact r.symm
   · simp only[g,and_self,↓reduceIte,mO1,oM,mul_zero,add_zero];exact s.symm
 · by_cases d:i=n j (ag q)
   · subst d
     have f:N (n j (ag q)) q≠N j q:=bG q j;rw[iP (Or.inr rfl),iN c,iP rfl,k]
     by_cases g:N j q=1
     · have e:N (n j (ag q)) q≠1:=by rwa [g] at f
       simp only[g,e,false_and,↓reduceIte,mul_zero,zero_add,mO1,oM]
       calc 1/(r2_:C_)=star w_*(I_*((1-I_)/2)):=l.symm
         _ = star w_*((1-I_)/2*I_):=by ring
     · have m:N j q=0:=by cases h:N j q with | mk v hv=>simp_all;omega
       have e:N (n j (ag q)) q=1:=by cases h:N (n j (ag q)) q with | mk v hv=>simp_all;omega
       simp only[g,e,and_false,↓reduceIte,mul_zero,zero_add,mO1,oM];exact l.symm
   · rw[iN (by tauto),iN c,iN d];simp
private lemma ei (g:Gate 3) (b:g.isT=false):ax g.mat:=by
 cases g with
 | H q=>
   rw[eL];exact eh (by rw[star_star,mul_comm];exact ab)
     (bE (bE (bp 0 (ag q) false) (bp (ag q) 0 false)) (bp 0 (ag q) false))
 | S q=>rw[eK];exact bv (.S q)
 | Sdg q=>rw[eo];exact aS (bv (.S q))
 | T q=>simp[Gate.isT] at b
 | Tdg q=>simp[Gate.isT] at b
 | X q=>rw[eI];exact dj (ag q)
 | Z q=>rw[eH];exact di (ag q)
 | CNOT c t=>
   by_cases h:c=t
   · have a:Gate.mat (.CNOT c t)=1:=by
       ext x y;simp[Gate.mat,controlled,h,m1]
     rw[a];exact cQ
   · rw[ej c t h];exact bv (.CNOT c t h)
 | CZ c t=>
   by_cases h:c=t
   · have a:Gate.mat (.CZ c t)=1:=by
       ext x y;simp[Gate.mat,controlled,h,m1]
     rw[a];exact cQ
   · rw[eB c t h];exact bv (.CZ c t h)
private lemma eJ (q:F3):Gate.mat (.T q)=o 0 (ag q) false:=by
 rw[Gate.mat,bn q matT w_ (by intro a b;fin_cases a<;>fin_cases b<;>simp[matT])]
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mD,o,aL,J,mAA,mSA,m1,a5,al,bs,aF,a9,bFT,↓reduceIte,oS,oM,sE1]
 by_cases c:i=j
 · subst c;cases D (ag q) i<;>simp<;>ring
 · simp[c]
private lemma en (q:F3):Gate.mat (.Tdg q)=(star omega)•o 0 (ag q) true:=by
 rw[Gate.mat,bn q matTdg (star omega) (by intro a b;fin_cases a<;>fin_cases b<;>simp[matTdg])]
 ext x y;rw[<- O x,<- O y]
 generalize W x=i;generalize W y=j;simp only[mD,o,aL,J,mAA,mSA,m1,a5,al,bs,aF,a9,bFT,↓reduceIte,oM,sE1]
 by_cases c:i=j
 · subst c;cases D (ag q) i
   · simp only[bFT,↓reduceIte,mO1,mul_neg,neg_one_mul];rw[show (1:C_)=star w_*w_ by rw[mul_comm,ab]];ring
   · simp only[↓reduceIte,bTF,mul_neg,mO1,neg_neg];ring
 · simp[c]
private lemma da {K:O3} (f:ax K) (L:List (Y×B_)) (d:∀ x ∈ L,x.1≠(0,0)):∃ L':List (Y×B_),L'.length=L.length/\(∀ x ∈ L',x.1≠(0,0))/\K*aa L*Kᴴ=aa L':=by
 induction L with
 | nil=>exact ⟨[],rfl,by simp,by simp[aa,f.1]⟩
 | cons x tl ih=>
   rcases cO f x.1 (d x List.mem_cons_self) x.2 with ⟨p',s',e,g⟩;rcases ih (fun y hy=>d y (List.mem_cons_of_mem x hy)) with ⟨L',b,c,a⟩
   refine ⟨(p',s') :: L',by simp[b],fun y hy=>(List.mem_cons.mp hy).elim (fun h=>h ▸ e) (c y),?_⟩
   simp only[aa,List.map_cons,lP] at a ⊢;rw[am f,g,a]
private lemma dX (C:Circuit 3):∃ (L:List (Y×B_)) (K:O3) (α:C_),L.length=C.tCount/\(∀ x ∈ L,x.1≠(0,0))/\ax K/\α*star α=1/\C.mat=α•(aa L*K):=by
 induction C using List.reverseRecOn with
 | nil=>exact ⟨[],1,1,rfl,by simp,cQ,by simp,by simp[Circuit.mat,aa]⟩
 | append_singleton C g ih=>
   rcases ih with ⟨L,K,α,a,b,j,hα,i⟩
   have e:Circuit.mat (C++[g])=g.mat*Circuit.mat C:=by simp[Circuit.mat,List.foldl_append]
   have l:Circuit.tCount (C++[g])=Circuit.tCount C+if g.isT then 1 else 0:=by simp only[Circuit.tCount,List.countP_append,List.countP_cons,List.countP_nil];cases g.isT<;>simp
   rw[e,l,i]
   cases m:g.isT
   · have k:=ei g m
     rcases da k L b with ⟨L',c,f,d⟩
     refine ⟨L',g.mat*K,α,by simp[c,a],f,bE k j,hα,?_⟩
     rw[mS];apply cA (α•·);rw[<- d];simp only[mA];rw[<- mA g.matᴴ g.mat,k.2.1,oM]
   · cases g with
     | T q=>
       refine ⟨((0,ag q),false) :: L,K,α,by simp[a],fun y hy=>(List.mem_cons.mp hy).elim (fun h hc=>dl q (Prod.mk.inj (h ▸ hc)).2) (b y),j,hα,by rw[eJ,mS];simp only[aa,List.map_cons,lP,mA]⟩
     | Tdg q=>
       refine ⟨((0,ag q),true) :: L,K,star w_*α,by simp[a],fun y hy=>(List.mem_cons.mp hy).elim (fun h hc=>dl q (Prod.mk.inj (h ▸ hc)).2) (b y),j,by rw[star_mul',star_star,show star w_*α*(w_*star α)=(w_*star omega)*(α*star α) by ring,ab,hα,mO1],
         by rw[en,sM,mS,sS];simp only[aa,List.map_cons,lP,mA]⟩
     | H _ | S _ | Sdg _ | X _ | Z _ | CNOT _ _ | CZ _ _=>simp[Gate.isT] at m
private theorem main_proof:∀ C:Circuit 3,Circuit.mat C=ccz->7<=Circuit.tCount C:=by
 intro C z
 by_contra hlt
 have h0:C.tCount<=6:=by omega
 rcases dX C with ⟨U,K,α,B,p,hK,hα,v⟩;let w:B3:=fun _=>1;let X:=ad (W w) 0;have P:=dj (W w);let L:=U.map (fun x=>(x.1,xor x.2 (D (W w) x.1.2)));let F:=X*K*Xᴴ;have Q:ax F:=bE (bE P hK) (aS P)
 have G:L.length<=6:=by simp only[L,List.length_map];omega
 have g:∀ x ∈ L,x.1≠(0,0):=fun x hx=>by rcases List.mem_map.mp hx with ⟨y,I,rfl⟩;exact p y I
 have t:α•(aa L*F)=ak:=by rw[<- dN (W w) U,<- am P,<- sM,<- mS,<- v,z];exact es w
 let r:=L.take 3;let q:=L.drop 3;have e:L=r++q:=(List.take_append_drop 3 L).symm;have A:r.length<=3:=List.length_take_le 3 L
 have i:q.length<=3:=by simp[q];omega
 have m:∀ x ∈ r,x.1≠(0,0):=fun x hx=>g x (List.mem_of_mem_take hx);have l:∀ x ∈ q,x.1≠(0,0):=fun x hx=>g x (List.mem_of_mem_drop hx)
 have d:α•(aa r*(aa q*F))=ak:=by rw[<- t,e];simp only[aa,List.map_append,List.prod_append,mA]
 have s:aa q*F=(star α)•((aa r)ᴴ*ak):=by have R:=cA (fun M=>(star α)•((aa r)ᴴ*M)) d;rw[mS,sS,mul_comm (star α) α,hα,oS,<- mA,(dA r).2,oM] at R;exact R
 rcases cK r with ⟨β,hβ,k⟩;let c:=r.reverse.map (fun x=>(x.1,!x.2))
 have f:c.length<=3:=by simp[c];omega
 have j:∀ x ∈ c,x.1≠(0,0):=fun x hx=>by
   rcases List.mem_map.mp hx with ⟨y,I,rfl⟩;exact m y (List.mem_reverse.mp I)
 have u:bM (aa q)=bM (aa c*ak):=by rw[<- cT (aa q) F Q,s,k,sM,sS];apply c3;rw[star_mul',star_star,show star α*β*(α*star β)=(α*star α)*(β*star β) by ring,hα,hβ,mO1]
 exact (fun (a b:R_) (_:a=b) (_:26<=a) (_:b<=25)=>by linarith) _ _
   u (ex q i l) (ew c f j)
end
end ccz_bound
section toffoli_bridge
open PEqualBQP

private lemma ld17_fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma ld17_sum_onQubit {n : ℕ} (q : Fin n) (f : Bits n → ℂ) (x : Bits n)
    (hf : ∀ z, ¬ (∀ j, j ≠ q → x j = z j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  let z0 : Bits n := Function.update x q 0
  let z1 : Bits n := Function.update x q 1
  have hne : z0 ≠ z1 := by
    intro h
    have hq := congrFun h q
    simp [z0, z1] at hq
  rw [← Finset.sum_subset (Finset.subset_univ ({z0, z1} : Finset (Bits n)))]
  · exact Finset.sum_pair hne
  · intro z _ hz
    apply hf z
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ld17_fin2_cases (z q) with hq | hq
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simp [z0, hq]
      · simp [z0, hj, (hall j hj).symm]
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simp [z1, hq]
      · simp [z1, hj, (hall j hj).symm]

private lemma ld17_onQubit_mul_apply {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Op n) (x y : Bits n) :
    (onQubit q g * U) x y =
      g (x q) 0 * U (Function.update x q 0) y + g (x q) 1 * U (Function.update x q 1) y := by
  have hupd : ∀ (b : Fin 2), ∀ j, j ≠ q → x j = Function.update x q b j := by
    intro b j hj
    simp [hj]
  rw [Matrix.mul_apply, ld17_sum_onQubit q _ x]
  · simp only [onQubit, Matrix.of_apply, ite_eq_left (hupd 0), ite_eq_left (hupd 1),
      Function.update_self]
  · intro z hz
    simp [onQubit, hz]

private lemma ld17_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma ld17_inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, ld17_sqrt2_sq]
  norm_num

private lemma ld17_ccz_update_eq (x : Bits 3) (b : Fin 2) :
    Function.update x 2 b = (fun _ => 1) ↔ (x 0 = 1 ∧ x 1 = 1) ∧ b = 1 := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := congrFun h 0; simpa using this
    · have := congrFun h 1; simpa using this
    · have := congrFun h 2; simpa using this
  · rintro ⟨⟨h0, h1⟩, hb⟩
    funext i
    fin_cases i <;> simp [h0, h1, hb]

private lemma ld17_update_eq_iff (x y : Bits 3) (b : Fin 2) :
    Function.update x 2 b = y ↔ (x 0 = y 0 ∧ x 1 = y 1) ∧ y 2 = b := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := congrFun h 0; simpa using this
    · have := congrFun h 1; simpa using this
    · have := congrFun h 2; simpa using this.symm
  · rintro ⟨⟨h0, h1⟩, h2⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2]

private lemma ld17_h_ccz_h_entry (x y : Bits 3) :
    ((Gate.H (2 : Fin 3)).mat * ccz * (Gate.H (2 : Fin 3)).mat) x y = toffoli x y := by
  simp only [Gate.mat, Matrix.mul_assoc]
  rw [ld17_onQubit_mul_apply]
  have hmul : ∀ z : Bits 3, (ccz * onQubit (2 : Fin 3) matH) z y =
      (if z = (fun _ => 1) then (-1 : ℂ) else 1) * onQubit (2 : Fin 3) matH z y := by
    intro z
    simp [ccz, Matrix.diagonal_mul]
  rw [hmul, hmul]
  have hmatch0 : (∀ j : Fin 3, j ≠ 2 → Function.update x 2 0 j = y j) ↔
      (x 0 = y 0 ∧ x 1 = y 1) := by
    constructor
    · intro h; exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩
    · rintro ⟨h0, h1⟩ j hj
      fin_cases j
      · simpa using h0
      · simpa using h1
      · exact absurd rfl hj
  have hmatch1 : (∀ j : Fin 3, j ≠ 2 → Function.update x 2 1 j = y j) ↔
      (x 0 = y 0 ∧ x 1 = y 1) := by
    constructor
    · intro h; exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩
    · rintro ⟨h0, h1⟩ j hj
      fin_cases j
      · simpa using h0
      · simpa using h1
      · exact absurd rfl hj
  simp only [onQubit, Matrix.of_apply, hmatch0, hmatch1, Function.update_self,
    ld17_ccz_update_eq, toffoli]
  by_cases hxy : x 0 = y 0 ∧ x 1 = y 1
  · simp only [hxy]
    have hself : y = x ↔ y 2 = x 2 := by
      constructor
      · intro h; rw [h]
      · intro h; funext i; fin_cases i <;> simp [hxy.1, hxy.2, h]
    have hflip : y = Function.update x 2 (1 - x 2) ↔ y 2 = 1 - x 2 := by
      rw [eq_comm, ld17_update_eq_iff]
      exact and_iff_right hxy
    by_cases h01 : y 0 = 1 ∧ y 1 = 1
    · simp only [h01, true_and, ite_true, Fin.isValue, Fin.reduceEq, ite_false,
        one_mul, neg_mul, hflip]
      rcases ld17_fin2_cases (x 2) with hx | hx <;> rcases ld17_fin2_cases (y 2) with hy | hy <;>
        simp [hx, hy, matH] <;>
        ring_nf <;>
        simp only [ld17_inv_sqrt2_sq] <;>
        norm_num
    · simp only [h01, false_and, ite_false, one_mul, hself]
      rcases ld17_fin2_cases (x 2) with hx | hx <;> rcases ld17_fin2_cases (y 2) with hy | hy <;>
        simp [hx, hy, matH] <;>
        ring_nf <;>
        simp only [ld17_inv_sqrt2_sq] <;>
        norm_num
  · simp only [hxy, ite_false, mul_zero]
    have hne : y ≠ x := by
      intro h; apply hxy; rw [h]; exact ⟨rfl, rfl⟩
    have hne' : y ≠ Function.update x 2 (1 - x 2) := by
      intro h; apply hxy
      rw [h]; simp
    simp [hne, hne']

private lemma ld17_h_ccz_h :
    (Gate.H (2 : Fin 3)).mat * ccz * (Gate.H (2 : Fin 3)).mat = toffoli := by
  ext x y
  exact ld17_h_ccz_h_entry x y

private lemma ld17_fnd_sqrt2_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma ld17_inv_sqrt2_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, ld17_fnd_sqrt2_sq, one_div]

private lemma ld17_sum_bits_eq_update {n : ℕ} (q : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z, (¬ ∀ j, j ≠ q → z j = x j) → f z = 0) :
    ∑ z : Bits n, f z = f (Function.update x q 0) + f (Function.update x q 1) := by
  have hne : Function.update x q 0 ≠ Function.update x q 1 := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x q 0, Function.update x q 1} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    generalize hzq : z q = a
    fin_cases a
    · left
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj
    · right
      funext j
      by_cases hj : j = q
      · subst hj; simpa using hzq
      · rw [Function.update_of_ne hj]; exact hall j hj

private lemma ld17_onQubit_mul {n : ℕ} (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit q A * onQubit q B = onQubit q (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ j, j ≠ q → x j = y j
  · rw [ld17_sum_bits_eq_update q x]
    · simp only [onQubit, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Function.update_self]
      have h0x : ∀ j, j ≠ q → x j = Function.update x q 0 j := fun j hj => (Function.update_of_ne hj _ _).symm
      have h1x : ∀ j, j ≠ q → x j = Function.update x q 1 j := fun j hj => (Function.update_of_ne hj _ _).symm
      have h0y : ∀ j, j ≠ q → Function.update x q 0 j = y j := fun j hj => by rw [Function.update_of_ne hj]; exact hxy j hj
      have h1y : ∀ j, j ≠ q → Function.update x q 1 j = y j := fun j hj => by rw [Function.update_of_ne hj]; exact hxy j hj
      split_ifs <;> first | rfl | exact absurd hxy ‹_› | exact absurd h0x ‹_› | exact absurd h1x ‹_› | exact absurd h0y ‹_› | exact absurd h1y ‹_›
    · intro z hz
      simp only [onQubit, Matrix.of_apply]
      have : ¬ ∀ j, j ≠ q → x j = z j := fun h => hz fun j hj => (h j hj).symm
      simp [this]
  · simp only [onQubit, Matrix.of_apply, hxy, ite_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : ∀ j, j ≠ q → x j = z j
    · have hzy : ¬ ∀ j, j ≠ q → z j = y j := fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
      simp [hzy]
    · simp [hxz]

private lemma ld17_matH_sq : matH * matH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [ld17_inv_sqrt2_mul]
    norm_num
  · ring
  · ring
  · have hneg : -1 / (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
    rw [hneg, ld17_inv_sqrt2_mul]
    norm_num

private lemma ld17_onQubit_one {n : ℕ} (q : Fin n) : onQubit q 1 = 1 := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · by_cases hall : ∀ j, j ≠ q → x j = y j
    · have hq : x q ≠ y q := fun heq => h (funext fun j => if hj : j = q then hj ▸ heq else hall j hj)
      simp [h, hq]
    · simp [hall, h]

private lemma ld17_h_sq :
    (Gate.H (2 : Fin 3)).mat * (Gate.H (2 : Fin 3)).mat = 1 := by
  change onQubit (2 : Fin 3) matH * onQubit (2 : Fin 3) matH = 1
  rw [ld17_onQubit_mul, ld17_matH_sq, ld17_onQubit_one]

private lemma ld17_foldl_mul_right {n : ℕ} (C : Circuit n) (M : Op n) :
    C.foldl (fun U g => g.mat * U) M = Circuit.mat C * M := by
  induction C generalizing M with
  | nil => simp [Circuit.mat]
  | cons g C ih =>
    simp only [Circuit.mat, List.foldl_cons, mul_one]
    rw [ih (g.mat * M), ih g.mat, Matrix.mul_assoc]

private lemma ld17_mat_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.mat (C₁ ++ C₂) = Circuit.mat C₂ * Circuit.mat C₁ := by
  change (C₁ ++ C₂).foldl (fun U g => g.mat * U) 1 = Circuit.mat C₂ * Circuit.mat C₁
  rw [List.foldl_append]
  exact ld17_foldl_mul_right C₂ (Circuit.mat C₁)

private lemma ld17_mat_singleton {n : ℕ} (g : Gate n) :
    Circuit.mat [g] = g.mat := by
  simp [Circuit.mat]

private lemma ld17_tCount_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.tCount (C₁ ++ C₂) = Circuit.tCount C₁ + Circuit.tCount C₂ := by
  unfold Circuit.tCount
  exact List.countP_append

private lemma ld17_tCount_H :
    Circuit.tCount ([Gate.H (2 : Fin 3)] : Circuit 3) = 0 := by
  simp [Circuit.tCount, Gate.isT]

private theorem ld17_main :
    ∀ C : Circuit 3, Circuit.mat C = toffoli → 7 ≤ Circuit.tCount C := by
  intro C hC
  let hgate : Circuit 3 := [Gate.H (2 : Fin 3)]
  let C' : Circuit 3 := hgate ++ C ++ hgate
  have hmat : Circuit.mat C' = ccz := by
    have hgate_mat : Circuit.mat hgate = (Gate.H (2 : Fin 3)).mat :=
      ld17_mat_singleton _
    calc Circuit.mat C'
        = Circuit.mat hgate * Circuit.mat (hgate ++ C) :=
            ld17_mat_append (hgate ++ C) hgate
      _ = Circuit.mat hgate * (Circuit.mat C * Circuit.mat hgate) := by
            rw [ld17_mat_append hgate C]
      _ = (Gate.H (2 : Fin 3)).mat * (toffoli * (Gate.H (2 : Fin 3)).mat) := by
            rw [hgate_mat, hC]
      _ = (Gate.H (2 : Fin 3)).mat *
            (((Gate.H (2 : Fin 3)).mat * ccz * (Gate.H (2 : Fin 3)).mat) *
              (Gate.H (2 : Fin 3)).mat) := by
            rw [← ld17_h_ccz_h]
      _ = ((Gate.H (2 : Fin 3)).mat * (Gate.H (2 : Fin 3)).mat) * ccz *
            ((Gate.H (2 : Fin 3)).mat * (Gate.H (2 : Fin 3)).mat) := by
            simp only [Matrix.mul_assoc]
      _ = ccz := by
            rw [ld17_h_sq, one_mul, mul_one]
  have ht : Circuit.tCount C' = Circuit.tCount C := by
    have hgate_t : Circuit.tCount hgate = 0 := ld17_tCount_H
    calc Circuit.tCount C'
        = Circuit.tCount (hgate ++ C) + Circuit.tCount hgate :=
            ld17_tCount_append (hgate ++ C) hgate
      _ = Circuit.tCount hgate + Circuit.tCount C + Circuit.tCount hgate := by
            rw [ld17_tCount_append hgate C]
      _ = Circuit.tCount C := by
            rw [hgate_t, zero_add, add_zero]
  rw [← ht]
  exact main_proof C' hmat

end toffoli_bridge

section fredkin_exact
open PEqualBQP

private lemma ld21_fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma ld21_row_single {n : ℕ} (M U : Op n) (x w y : Bits n) (h : ∀ z, z ≠ w → M x z = 0) :
    (M * U) x y = M x w * U w y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · intro z _ hz
    rw [h z hz, zero_mul]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

private lemma ld21_row_diag {n : ℕ} (q : Fin n) (g : Matrix (Fin 2) (Fin 2) ℂ) (h01 : g 0 1 = 0)
    (h10 : g 1 0 = 0) (U : Op n) (x y : Bits n) :
    (onQubit q g * U) x y = g (x q) (x q) * U x y := by
  rw [ld21_row_single _ _ x x y]
  · simp [onQubit]
  · intro z hzx
    simp only [onQubit, Matrix.of_apply]
    split_ifs with h
    · have hq : x q ≠ z q := by
        intro hq
        apply hzx
        funext j
        by_cases hj : j = q
        · subst hj
          exact hq.symm
        · exact (h j hj).symm
      rcases ld21_fin2_cases (x q) with ha | ha <;> rcases ld21_fin2_cases (z q) with hb | hb <;>
        simp_all
    · rfl

private def ld21_flipIf {n : ℕ} (c t : Fin n) (x : Bits n) : Bits n :=
  if x c = 1 then Function.update x t (1 - x t) else x

private lemma ld21_row_cnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) (U : Op n) (x y : Bits n) :
    (controlled c t matX * U) x y = U (ld21_flipIf c t x) y := by
  rw [ld21_row_single _ _ x (ld21_flipIf c t x) y]
  · rcases ld21_fin2_cases (x c) with hc | hc
    · simp [controlled, ld21_flipIf, hct, hc]
    · have hne : ∀ j, j ≠ t → x j = Function.update x t (1 - x t) j := by
        intro j hj
        simp [hj]
      have hf : ld21_flipIf c t x = Function.update x t (1 - x t) := by
        simp [ld21_flipIf, hc]
      have hc0 : ¬ (x c = 0) := by
        rw [hc]
        decide
      have hent : controlled c t matX x (Function.update x t (1 - x t)) = 1 := by
        simp only [controlled, Matrix.of_apply]
        rw [ite_eq_right hct, ite_eq_right hc0, ite_eq_left hne, Function.update_self]
        rcases ld21_fin2_cases (x t) with ht | ht <;> rw [ht] <;> rfl
      rw [hf, hent, one_mul]
  · intro z hz
    rcases ld21_fin2_cases (x c) with hc | hc
    · have hz' : z ≠ x := by simpa [ld21_flipIf, hc] using hz
      simp [controlled, hct, hc, Ne.symm hz']
    · simp only [ld21_flipIf, hc, ite_true] at hz
      simp only [controlled, Matrix.of_apply, ite_eq_right hct, hc]
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
      split_ifs with h
      · have hzt : z t = x t := by
          rcases ld21_fin2_cases (x t) with ht | ht <;> rcases ld21_fin2_cases (z t) with hz' | hz' <;>
            simp_all <;>
          · exfalso
            apply hz
            funext j
            by_cases hj : j = t
            · subst hj
              simp [hz']
            · simp [hj, h j hj]
        rw [hzt]
        rcases ld21_fin2_cases (x t) with ht | ht <;> simp [ht, matX]
      · rfl

private lemma ld21_row_T {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.T q).mat * U) x y = (if x q = 1 then omega else 1) * U x y := by
  show (onQubit q matT * U) x y = _
  rw [ld21_row_diag q matT (by simp [matT]) (by simp [matT])]
  rcases ld21_fin2_cases (x q) with h | h <;> simp [h, matT]

private lemma ld21_row_Tdg {n : ℕ} (q : Fin n) (U : Op n) (x y : Bits n) :
    ((Gate.Tdg q).mat * U) x y = (if x q = 1 then star omega else 1) * U x y := by
  show (onQubit q matTdg * U) x y = _
  rw [ld21_row_diag q matTdg (by simp [matTdg]) (by simp [matTdg])]
  rcases ld21_fin2_cases (x q) with h | h <;> simp [h, matTdg]

private lemma ld21_row_CNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) (U : Op n) (x y : Bits n) :
    ((Gate.CNOT c t).mat * U) x y = U (ld21_flipIf c t x) y :=
  ld21_row_cnot c t hct U x y

private lemma ld21_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma ld21_omega_sq : omega ^ 2 = Complex.I := by
  rw [omega, div_pow, ld21_sqrt2_sq, add_sq, Complex.I_sq]
  ring

private lemma ld21_omega_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, ld21_omega_sq, Complex.I_sq]

private lemma ld21_omega_eight : omega ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, ld21_omega_four]
  norm_num

private lemma ld21_star_omega : star omega = omega ^ 7 := by
  have h7 : omega ^ 7 = -(Complex.I * omega) := by
    rw [show 7 = 4 + 2 + 1 from rfl, pow_add, pow_add, ld21_omega_four, ld21_omega_sq, pow_one]
    ring
  rw [h7, omega, Complex.star_def, map_div₀, Complex.conj_ofReal, map_add, map_one,
    Complex.conj_I, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I_sq

private lemma ld21_omega_pow_mod (k : ℕ) : omega ^ k = omega ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, ld21_omega_eight, one_pow, one_mul]

private lemma ld21_bits3_eq (x : Bits 3) : x = ![x 0, x 1, x 2] := by
  funext i
  fin_cases i <;> rfl

private def ld21_C_ccz : Circuit 3 :=
  [Gate.T 0, Gate.T 1, Gate.T 2, Gate.CNOT 0 1, Gate.Tdg 1, Gate.CNOT 1 2, Gate.T 2,
    Gate.CNOT 0 2, Gate.Tdg 2, Gate.CNOT 0 1, Gate.CNOT 1 2, Gate.CNOT 0 2, Gate.Tdg 2,
    Gate.CNOT 0 2]

private lemma ld21_ccz_perm (x : Bits 3) :
    ld21_flipIf (0 : Fin 3) 1 (ld21_flipIf 1 2 (ld21_flipIf 0 2
      (ld21_flipIf 0 1 (ld21_flipIf 1 2 (ld21_flipIf 0 2 (ld21_flipIf 0 2 x)))))) = x := by
  rw [ld21_bits3_eq x]
  generalize x 0 = a, x 1 = b, x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (funext i; fin_cases i <;> decide)

private lemma ld21_C_ccz_mat : Circuit.mat ld21_C_ccz = ccz := by
  ext x y
  simp only [Circuit.mat, ld21_C_ccz, List.foldl_cons, List.foldl_nil]
  simp only [ld21_row_T, ld21_row_Tdg, ld21_row_CNOT, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply, ccz, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ld21_bits3_eq x]
    generalize x 0 = a, x 1 = b, x 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp (config := { decide := true }) [ld21_star_omega] <;>
      ring_nf <;>
      rw [ld21_omega_pow_mod] <;>
      norm_num [ld21_omega_four]
  · simp [ld21_ccz_perm, hxy]

private def ld21_C_tof : Circuit 3 := Gate.H 2 :: ld21_C_ccz ++ [Gate.H 2]

private lemma ld21_C_tof_mat : Circuit.mat ld21_C_tof = toffoli := by
  have hconj : Circuit.mat ld21_C_tof = (Gate.H 2).mat * ccz * (Gate.H 2).mat := by
    simp only [Circuit.mat, ld21_C_tof, List.cons_append, List.foldl_cons, List.foldl_append,
      List.foldl_nil, mul_one]
    rw [ld17_foldl_mul_right, ld21_C_ccz_mat, Matrix.mul_assoc]
  rw [hconj]
  exact ld17_h_ccz_h

private def ld21_tofPerm (x : Bits 3) : Bits 3 :=
  if x 0 = 1 ∧ x 1 = 1 then Function.update x 2 (1 - x 2) else x

private lemma ld21_row_toffoli (U : Op 3) (x y : Bits 3) :
    (toffoli * U) x y = U (ld21_tofPerm x) y := by
  rw [ld21_row_single _ _ x (ld21_tofPerm x) y]
  · simp only [toffoli, ld21_tofPerm, Matrix.of_apply]
    split_ifs <;> simp_all
  · intro z hz
    simp only [toffoli, ld21_tofPerm, Matrix.of_apply] at hz ⊢
    split_ifs at hz ⊢ <;> simp_all

private def ld21_fredkin : Op 3 :=
  Matrix.of (fun x y : Bits 3 =>
    if x 0 = 1 then (if y = Function.update (Function.update x 1 (x 2)) 2 (x 1) then (1 : ℂ) else 0)
    else (if y = x then 1 else 0))

private lemma ld21_fredkin_perm (x : Bits 3) :
    ld21_flipIf (2 : Fin 3) 1 (ld21_tofPerm (ld21_flipIf (2 : Fin 3) 1 x)) =
      if x 0 = 1 then Function.update (Function.update x 1 (x 2)) 2 (x 1) else x := by
  rw [ld21_bits3_eq x]
  generalize x 0 = a, x 1 = b, x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (funext i; fin_cases i <;> decide)

private lemma ld21_cnot21_toffoli_cnot21 :
    (Gate.CNOT (2 : Fin 3) 1).mat * (toffoli * ((Gate.CNOT (2 : Fin 3) 1).mat * 1)) = ld21_fredkin := by
  ext x y
  rw [ld21_row_CNOT 2 1 (by decide), ld21_row_toffoli, ld21_row_CNOT 2 1 (by decide)]
  simp only [Matrix.one_apply, ld21_fredkin, Matrix.of_apply, ld21_fredkin_perm]
  by_cases h0 : x 0 = 1
  · simp only [h0, ite_true]
    exact if_congr eq_comm rfl rfl
  · simp only [h0, ite_false]
    exact if_congr eq_comm rfl rfl

private def ld21_C_fred : Circuit 3 := [Gate.CNOT 2 1] ++ ld21_C_tof ++ [Gate.CNOT 2 1]

private lemma ld21_C_fred_tCount : Circuit.tCount ld21_C_fred = 7 := by
  decide

private lemma ld21_C_fred_mat : Circuit.mat ld21_C_fred = ld21_fredkin := by
  simp only [Circuit.mat, ld21_C_fred, List.cons_append, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rw [ld17_foldl_mul_right, ld21_C_tof_mat]
  exact ld21_cnot21_toffoli_cnot21

private lemma ld21_cnot21_sq :
    (Gate.CNOT (2 : Fin 3) 1).mat * (Gate.CNOT (2 : Fin 3) 1).mat = 1 := by
  have h : (Gate.CNOT (2 : Fin 3) 1).mat * ((Gate.CNOT (2 : Fin 3) 1).mat * 1) = 1 := by
    ext x y
    rw [ld21_row_CNOT 2 1 (by decide), ld21_row_CNOT 2 1 (by decide)]
    have hinv : ld21_flipIf (2 : Fin 3) 1 (ld21_flipIf (2 : Fin 3) 1 x) = x := by
      rw [ld21_bits3_eq x]
      generalize x 0 = a, x 1 = b, x 2 = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        (funext i; fin_cases i <;> decide)
    rw [hinv]
  simpa using h

private lemma ld21_cnot21_fredkin_cnot21 :
    (Gate.CNOT (2 : Fin 3) 1).mat * ld21_fredkin * (Gate.CNOT (2 : Fin 3) 1).mat = toffoli := by
  have htf : (Gate.CNOT (2 : Fin 3) 1).mat * toffoli * (Gate.CNOT (2 : Fin 3) 1).mat = ld21_fredkin := by
    simpa [Matrix.mul_assoc] using ld21_cnot21_toffoli_cnot21
  calc (Gate.CNOT (2 : Fin 3) 1).mat * ld21_fredkin * (Gate.CNOT (2 : Fin 3) 1).mat
      = (Gate.CNOT (2 : Fin 3) 1).mat *
          ((Gate.CNOT (2 : Fin 3) 1).mat * toffoli * (Gate.CNOT (2 : Fin 3) 1).mat) *
          (Gate.CNOT (2 : Fin 3) 1).mat := by rw [← htf]
    _ = ((Gate.CNOT (2 : Fin 3) 1).mat * (Gate.CNOT (2 : Fin 3) 1).mat) * toffoli *
          ((Gate.CNOT (2 : Fin 3) 1).mat * (Gate.CNOT (2 : Fin 3) 1).mat) := by
          simp only [Matrix.mul_assoc]
    _ = toffoli := by rw [ld21_cnot21_sq, one_mul, mul_one]

private lemma ld21_tCount_cnot21 :
    Circuit.tCount ([Gate.CNOT (2 : Fin 3) 1] : Circuit 3) = 0 := by
  simp [Circuit.tCount, Gate.isT]

private lemma ld21_lower :
    ∀ C : Circuit 3, Circuit.mat C = ld21_fredkin → 7 ≤ Circuit.tCount C := by
  intro C hC
  let cgate : Circuit 3 := [Gate.CNOT (2 : Fin 3) 1]
  let C' : Circuit 3 := cgate ++ C ++ cgate
  have hmat : Circuit.mat C' = toffoli := by
    have hgate_mat : Circuit.mat cgate = (Gate.CNOT (2 : Fin 3) 1).mat :=
      ld17_mat_singleton _
    calc Circuit.mat C'
        = Circuit.mat cgate * Circuit.mat (cgate ++ C) :=
            ld17_mat_append (cgate ++ C) cgate
      _ = Circuit.mat cgate * (Circuit.mat C * Circuit.mat cgate) := by
            rw [ld17_mat_append cgate C]
      _ = (Gate.CNOT (2 : Fin 3) 1).mat * (ld21_fredkin * (Gate.CNOT (2 : Fin 3) 1).mat) := by
            rw [hgate_mat, hC]
      _ = (Gate.CNOT (2 : Fin 3) 1).mat * ld21_fredkin * (Gate.CNOT (2 : Fin 3) 1).mat := by
            rw [← Matrix.mul_assoc]
      _ = toffoli := ld21_cnot21_fredkin_cnot21
  have ht : Circuit.tCount C' = Circuit.tCount C := by
    have hgate_t : Circuit.tCount cgate = 0 := ld21_tCount_cnot21
    calc Circuit.tCount C'
        = Circuit.tCount (cgate ++ C) + Circuit.tCount cgate :=
            ld17_tCount_append (cgate ++ C) cgate
      _ = Circuit.tCount cgate + Circuit.tCount C + Circuit.tCount cgate := by
            rw [ld17_tCount_append cgate C]
      _ = Circuit.tCount C := by
            rw [hgate_t, zero_add, add_zero]
  rw [← ht]
  exact ld17_main C' hmat

theorem ld21_main :
    (fun k : ℕ => let U : PEqualBQP.Op 3 := Matrix.of (fun x y : PEqualBQP.Bits 3 => if x 0 = 1 then (if y = Function.update (Function.update x 1 (x 2)) 2 (x 1) then (1 : ℂ) else 0) else (if y = x then 1 else 0)); (∃ C : PEqualBQP.Circuit 3, PEqualBQP.Circuit.mat C = U ∧ PEqualBQP.Circuit.tCount C = k) ∧ (∀ C : PEqualBQP.Circuit 3, PEqualBQP.Circuit.mat C = U → k ≤ PEqualBQP.Circuit.tCount C)) 7 :=
  ⟨⟨ld21_C_fred, ld21_C_fred_mat, ld21_C_fred_tCount⟩, ld21_lower⟩

end fredkin_exact
end PEqualBQP.Outside.L_deq_21

theorem PEqualBQP.Outside.L_deq_21 :
    (fun k : ℕ => let U : PEqualBQP.Op 3 := Matrix.of (fun x y : PEqualBQP.Bits 3 => if x 0 = 1 then (if y = Function.update (Function.update x 1 (x 2)) 2 (x 1) then (1 : ℂ) else 0) else (if y = x then 1 else 0)); (∃ C : PEqualBQP.Circuit 3, PEqualBQP.Circuit.mat C = U ∧ PEqualBQP.Circuit.tCount C = k) ∧ (∀ C : PEqualBQP.Circuit 3, PEqualBQP.Circuit.mat C = U → k ≤ PEqualBQP.Circuit.tCount C)) 7 :=
  PEqualBQP.Outside.L_deq_21.ld21_main
