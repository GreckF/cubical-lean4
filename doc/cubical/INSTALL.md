# Installing Cubical Lean locally · 本地安装

[English](#english) · [中文](#中文)

> This is a for-fun vibe project; see the disclaimer in the [README](../../README.md).
> 本项目仅供娱乐，见 [README](../../README.md) 中的免责声明。

---

## English

### The quick way: elan (Linux x86_64)

If you just want to write cubical Lean, you don't need this repository at all.
[elan](https://github.com/leanprover/elan), Lean's toolchain manager, can download our toolchain from
the [GitHub release](https://github.com/GreckF/cubical-lean4/releases/tag/cubical-v2.1). That toolchain
already contains the compiled cubical library, so `import Cubical` works without `LEAN_PATH`.

1. Install elan (skip this step if you already have it):

   ```bash
   curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
   ```

   Open a new terminal afterwards, so that `~/.elan/bin` is on your `PATH`.
2. Make a folder for your cubical files and tell elan which toolchain it uses:

   ```bash
   mkdir my-cubical && cd my-cubical && echo "GreckF/cubical-lean4:cubical-v2.1" > lean-toolchain
   ```

3. Write `Hello.lean` there:

   ```lean
   prelude
   import Cubical

   def myRefl {A : Type} (a : A) : a ≡ a := fun _ => a

   #reduce Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero)
   ```

4. Check it from the terminal with `lean Hello.lean` (the first run downloads the toolchain, about
   80 MB), or open the folder in VS Code with the official **Lean 4** extension (`leanprover.lean4`).

You also need the runtime libraries GMP and libuv: `sudo apt install libgmp10 libuv1` (on Ubuntu 24.04
the package is called `libuv1t64`). macOS and other platforms have no prebuilt package yet: use
Option B below.

The library inside the release is a snapshot from when the release was built. A newer library comes
with a new release tag: change `lean-toolchain` to the new tag and elan downloads it. Lake is not part
of the toolchain, so this setup is for single files; see "Your own files and projects" below.

### The full setup: a clone of this repository

You need a clone if you want to read the library source, change the library, or work on the kernel.
There are two ways to get a working `lean` for it:

| | Prebuilt toolchain | Build from source |
|---|---|---|
| Platforms | Linux x86_64 only | Linux, macOS; Windows via WSL |
| Time | ~2 minutes | a few hours (first build) |
| Good for | writing cubical Lean | hacking on the kernel / elaborator |

Either way you end up with three things:

1. a `lean` binary from this fork (the cubical kernel lives inside it),
2. the cubical library compiled to `.olean` files (`cubical/build/lib`),
3. `LEAN_PATH` pointing at that library, so `import Cubical` uses your copy of the library.

### Option A: prebuilt toolchain (Linux x86_64)

You need `git`, `curl`, `python3`, and the runtime libraries GMP and libuv
(`sudo apt install libgmp10 libuv1`; on Ubuntu 24.04 the package is called `libuv1t64`).

**1. Get the sources** (you need them for the library):

```bash
git clone https://github.com/GreckF/cubical-lean4.git cubical-lean
```

```bash
cd cubical-lean
```

**2. Run the setup script.** It downloads the prebuilt toolchain
to `~/.cubical-lean`, installs [elan](https://github.com/leanprover/elan) if you don't have it,
registers the toolchain with elan under the name `cubical`, makes `build/release/stage1` point to it,
builds the library and checks `playground/Hello.lean`.

```bash
bash cubical/setup.sh
```

If everything worked, the last lines are `55` and `==> ready: open playground/Hello.lean`.

Prefer to do it by hand? The toolchain is on the `toolchain` branch, split in two parts:

```bash
curl -fLO https://raw.githubusercontent.com/GreckF/cubical-lean4/toolchain/cubical-lean-linux-x86_64.tar.gz.part00
```

```bash
curl -fLO https://raw.githubusercontent.com/GreckF/cubical-lean4/toolchain/cubical-lean-linux-x86_64.tar.gz.part01
```

```bash
cat cubical-lean-linux-x86_64.tar.gz.part0* > cubical-lean-linux-x86_64.tar.gz
```

```bash
echo "574718e299c528563ea805a056be657c49923b80e9321b17ac94f31c43478578  cubical-lean-linux-x86_64.tar.gz" | sha256sum -c
```

```bash
mkdir -p ~/.cubical-lean && tar xzf cubical-lean-linux-x86_64.tar.gz -C ~/.cubical-lean --strip-components=1
```

```bash
elan toolchain link cubical ~/.cubical-lean
```

```bash
mkdir -p build/release && ln -s ~/.cubical-lean build/release/stage1
```

```bash
cubical/build.sh
```

### Option B: build from source

You need `cmake` (≥ 3.10), a C/C++ compiler (clang or gcc), `python3`, GMP and libuv **with headers**:

- Debian/Ubuntu: `sudo apt install git cmake clang python3 libgmp-dev libuv1-dev`
- macOS (Homebrew): `brew install cmake gmp libuv` — not tested by us, but it is the same set of
  dependencies upstream Lean uses.
- Windows: use WSL and follow the Linux instructions.

Then:

```bash
git clone https://github.com/GreckF/cubical-lean4.git cubical-lean
```

```bash
cd cubical-lean && cmake --preset release
```

```bash
make -j$(nproc) -C build/release
```

The first build compiles Lean twice (stage0, then stage1) and takes a few hours on a laptop; later
builds are incremental. The result is `build/release/stage1/bin/lean`. Then build the library:

```bash
cubical/build.sh
```

If you use elan, link the build as a named toolchain too (handy for your own projects):

```bash
elan toolchain link cubical build/release/stage1
```

### Check that it works

From the repository root:

```bash
LEAN_PATH=cubical/build/lib build/release/stage1/bin/lean playground/Hello.lean
```

You should see `Int.pos 2`, `Int.negsuc Nat.zero` and `55`, and no errors. `lean --version` prints
the commit it was built from — handy when you are not sure which `lean` you are talking to.

### Editor setup (VS Code)

1. Install the official **Lean 4** extension (`leanprover.lean4`). There is no special cubical
   extension: the editor extension just starts `lean --server` from the toolchain, and the toolchain
   is where the cubical kernel lives.
2. The extension finds the toolchain through the `lean-toolchain` file next to your files:
   - in this repository, the root `lean-toolchain` says `build/release/stage1` and
     `playground/lean-toolchain` names the release (`GreckF/cubical-lean4:cubical-v2.1`), so elan downloads it there and the playground uses the released library rather than your local build;
   - in your own folder, create a `lean-toolchain` file containing the single word `cubical`.
3. The language server must see `LEAN_PATH`. The simplest way is to start VS Code from a terminal
   where it is set (use an absolute path):

   ```bash
   LEAN_PATH=$PWD/cubical/build/lib code .
   ```

   Or put `export LEAN_PATH=/absolute/path/to/cubical-lean/cubical/build/lib` in your shell profile.
   After changing it, run "Lean 4: Restart Server" (or restart VS Code).

Open `playground/Hello.lean`. Hover over terms, look at the infoview, break the `loop` clause on
purpose and enjoy the boundary error.

### Your own files and projects

- Every file starts with `prelude` and `import Cubical` (or a part of it). See the house rules in
  the README.
- To make a file importable, compile it to an `.olean` and put its directory on `LEAN_PATH` too:

  ```bash
  LEAN_PATH=/path/to/cubical/build/lib lean -o out/MyLib.olean MyLib.lean
  ```

  ```bash
  LEAN_PATH=/path/to/cubical/build/lib:out lean Main.lean
  ```

  Compile dependencies before the files that import them. Lake is not set up for cubical projects
  yet; `cubical/build.sh` shows how to compile a whole directory in import order, so the easiest
  route is to put your modules under `cubical/Cubical/` and let it do the work.
- There is no code generation: use `#reduce` and `example : … ≡ … := refl _`, not `#eval`.

### Updating

```bash
git pull
```

Then update the toolchain (rerun `bash cubical/setup.sh`, or `make -j$(nproc) -C build/release`
for a source build) and rebuild the library with `cubical/build.sh`. `.olean` files only work with
the exact `lean` that produced them; `build.sh` notices a newer `lean` and rebuilds everything.

### Troubleshooting

| Symptom | Likely cause and fix |
|---|---|
| `unknown module prefix 'Cubical'` / `object file ... does not exist` | `LEAN_PATH` is not set, is relative, or the library isn't built. Run `cubical/build.sh` and use an absolute `LEAN_PATH`. In VS Code, restart the server after setting it. |
| `error while loading shared libraries: libgmp.so.10` (or `libuv.so.1`) | Install the runtime libraries: `sudo apt install libgmp10 libuv1` (`libuv1t64` on Ubuntu 24.04). |
| Errors like `failed to read file ..., incompatible header` | The library was built with a different `lean`. Rerun `cubical/build.sh`. |
| The editor reports errors about `Prop`, `Eq` or `Init` | It is using a regular Lean toolchain. Check the `lean-toolchain` file and `lean --version`. |
| `elan: command not found` | Add `~/.elan/bin` to your `PATH`, or open a new terminal. |
| `make` dies with out-of-memory | Use fewer jobs: `make -j2 -C build/release`. |

### Uninstalling

Delete `~/.cubical-lean` and the cloned repository, and run `elan toolchain uninstall cubical`.

---

## 中文

### 最快的办法：elan（Linux x86_64）

如果你只是想写立方 Lean，完全不需要克隆这个仓库。Lean 的工具链管理器 [elan](https://github.com/leanprover/elan) 可以直接从 [GitHub Release](https://github.com/GreckF/cubical-lean4/releases/tag/cubical-v2.1) 下载我们的工具链。这个工具链里已经带了编译好的立方标准库，所以不用设 `LEAN_PATH`，`import Cubical` 就能用。

1. 安装 elan（已经装过就跳过）：

   ```bash
   curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
   ```

   装完开一个新终端，让 `~/.elan/bin` 进到 `PATH` 里。
2. 给你的立方文件建个文件夹，并告诉 elan 用哪个工具链：

   ```bash
   mkdir my-cubical && cd my-cubical && echo "GreckF/cubical-lean4:cubical-v2.1" > lean-toolchain
   ```

3. 在里面写一个 `Hello.lean`：

   ```lean
   prelude
   import Cubical

   def myRefl {A : Type} (a : A) : a ≡ a := fun _ => a

   #reduce Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero)
   ```

4. 在终端里用 `lean Hello.lean` 检查（第一次运行会下载工具链，大约 80 MB），或者用装了官方 **Lean 4** 扩展（`leanprover.lean4`）的 VS Code 打开这个文件夹。

另外需要运行库 GMP 和 libuv：`sudo apt install libgmp10 libuv1`（Ubuntu 24.04 上这个包叫 `libuv1t64`）。macOS 和其他平台暂时没有预编译包，请用下面的方式 B。

Release 里的标准库是发布那一刻的快照。新版的库会跟着新的 release tag 一起发布：把 `lean-toolchain` 改成新的 tag，elan 就会去下载。工具链里没有 Lake，所以这种方式适合写单个文件；多文件的做法见下面的“自己的文件和项目”。

### 完整安装：克隆本仓库

如果你想看标准库的源码、修改标准库或者折腾内核，就需要克隆仓库。这时有两种办法拿到能用的 `lean`：

| | 预编译工具链 | 从源码编译 |
|---|---|---|
| 平台 | 仅 Linux x86_64 | Linux、macOS；Windows 用 WSL |
| 耗时 | 约 2 分钟 | 几个小时（首次） |
| 适合 | 写立方 Lean | 改内核或 elaborator |

不管哪种，最后都会得到三样东西：

1. 这个分支的 `lean`（立方内核就在里面）；
2. 编译成 `.olean` 的立方库（`cubical/build/lib`）；
3. 指向这个库的 `LEAN_PATH`，这样 `import Cubical` 用的是你本地的这份库。

### 方式 A：预编译工具链（Linux x86_64）

需要 `git`、`curl`、`python3`，以及运行库 GMP 和 libuv（`sudo apt install libgmp10 libuv1`；Ubuntu 24.04 上这个包叫 `libuv1t64`）。

**1. 下载源码**（标准库在源码里）：

```bash
git clone https://github.com/GreckF/cubical-lean4.git cubical-lean
```

```bash
cd cubical-lean
```

**2. 运行安装脚本。** 它会做这些事：把预编译工具链下载到 `~/.cubical-lean`；如果你没有 [elan](https://github.com/leanprover/elan) 就装上；把工具链以 `cubical` 这个名字注册到 elan；让 `build/release/stage1` 指向它；编译标准库；最后检查一遍 `playground/Hello.lean`。

```bash
bash cubical/setup.sh
```

一切顺利的话，最后几行是 `55` 和 `==> ready: open playground/Hello.lean`。

想手动装？工具链放在 `toolchain` 分支上，拆成了两部分：

```bash
curl -fLO https://raw.githubusercontent.com/GreckF/cubical-lean4/toolchain/cubical-lean-linux-x86_64.tar.gz.part00
```

```bash
curl -fLO https://raw.githubusercontent.com/GreckF/cubical-lean4/toolchain/cubical-lean-linux-x86_64.tar.gz.part01
```

```bash
cat cubical-lean-linux-x86_64.tar.gz.part0* > cubical-lean-linux-x86_64.tar.gz
```

```bash
echo "574718e299c528563ea805a056be657c49923b80e9321b17ac94f31c43478578  cubical-lean-linux-x86_64.tar.gz" | sha256sum -c
```

```bash
mkdir -p ~/.cubical-lean && tar xzf cubical-lean-linux-x86_64.tar.gz -C ~/.cubical-lean --strip-components=1
```

```bash
elan toolchain link cubical ~/.cubical-lean
```

```bash
mkdir -p build/release && ln -s ~/.cubical-lean build/release/stage1
```

```bash
cubical/build.sh
```

### 方式 B：从源码编译

需要 `cmake`（≥ 3.10）、C/C++ 编译器（clang 或 gcc）、`python3`，以及**带头文件的** GMP 和 libuv：

- Debian/Ubuntu：`sudo apt install git cmake clang python3 libgmp-dev libuv1-dev`
- macOS（Homebrew）：`brew install cmake gmp libuv`。我们没在 macOS 上测过，不过依赖和上游 Lean 完全一样。
- Windows：用 WSL，按 Linux 的步骤来。

然后：

```bash
git clone https://github.com/GreckF/cubical-lean4.git cubical-lean
```

```bash
cd cubical-lean && cmake --preset release
```

```bash
make -j$(nproc) -C build/release
```

第一次构建要把 Lean 编两遍（先 stage0 再 stage1），在笔记本上要好几个小时，之后都是增量编译。产物是 `build/release/stage1/bin/lean`。接着编译标准库：

```bash
cubical/build.sh
```

如果你用 elan，也可以把编译结果注册成一个命名工具链，自己的项目用起来方便：

```bash
elan toolchain link cubical build/release/stage1
```

### 检查一下

在仓库根目录下运行：

```bash
LEAN_PATH=cubical/build/lib build/release/stage1/bin/lean playground/Hello.lean
```

应该看到 `Int.pos 2`、`Int.negsuc Nat.zero` 和 `55`，没有报错。`lean --version` 会打印它是从哪个提交编译出来的，拿不准用的是哪个 `lean` 时很好用。

### 编辑器设置（VS Code）

1. 安装官方的 **Lean 4** 扩展（`leanprover.lean4`）。不需要什么“立方专用”扩展：编辑器扩展只负责启动工具链里的 `lean --server`，立方内核在工具链里。
2. 扩展通过文件旁边的 `lean-toolchain` 找到工具链：
   - 在本仓库里，根目录的 `lean-toolchain` 写的是 `build/release/stage1`，`playground/lean-toolchain` 写的是 release（`GreckF/cubical-lean4:cubical-v2.1`），所以在 playground 里 elan 会下载它，用的是 release 里的标准库，而不是你本地编译的那份；
   - 在你自己的文件夹里，新建一个 `lean-toolchain` 文件，内容只写一个词 `cubical`。
3. 语言服务器必须能看到 `LEAN_PATH`。最简单的办法是在设好了它的终端里启动 VS Code（用绝对路径）：

   ```bash
   LEAN_PATH=$PWD/cubical/build/lib code .
   ```

   或者把 `export LEAN_PATH=/绝对路径/cubical-lean/cubical/build/lib` 写进 shell 配置文件。改完之后执行 “Lean 4: Restart Server”，或者重启 VS Code。

打开 `playground/Hello.lean`。把鼠标悬停在项上，看看 infoview，再故意把 `loop` 那一支改坏，欣赏一下边界报错。

### 自己的文件和项目

- 每个文件都以 `prelude` 和 `import Cubical`（或其中一部分）开头。具体规矩见 README。
- 想让一个文件能被别的文件导入，就把它编译成 `.olean`，并把它所在的目录也加进 `LEAN_PATH`：

  ```bash
  LEAN_PATH=/path/to/cubical/build/lib lean -o out/MyLib.olean MyLib.lean
  ```

  ```bash
  LEAN_PATH=/path/to/cubical/build/lib:out lean Main.lean
  ```

  要先编译被依赖的文件，再编译导入它们的文件。Lake 暂时还不支持立方项目；`cubical/build.sh` 演示了怎样按 import 顺序编译整个目录，所以最省事的办法是把你的模块放进 `cubical/Cubical/` 下面，让它代劳。
- 没有代码生成：用 `#reduce` 和 `example : … ≡ … := refl _`，不要用 `#eval`。

### 更新

```bash
git pull
```

然后更新工具链（重新运行 `bash cubical/setup.sh`；如果是从源码编译的，就运行 `make -j$(nproc) -C build/release`），再用 `cubical/build.sh` 重新编译标准库。`.olean` 只能配合生成它的那个 `lean` 使用；`build.sh` 发现 `lean` 变新了会自动全部重编。

### 常见问题

| 现象 | 可能的原因和解决办法 |
|---|---|
| `unknown module prefix 'Cubical'` / `object file ... does not exist` | 没设 `LEAN_PATH`、设成了相对路径，或者标准库还没编译。运行 `cubical/build.sh`，并使用绝对路径的 `LEAN_PATH`。在 VS Code 里，设好之后要重启语言服务器。 |
| `error while loading shared libraries: libgmp.so.10`（或 `libuv.so.1`） | 安装运行库：`sudo apt install libgmp10 libuv1`（Ubuntu 24.04 上是 `libuv1t64`）。 |
| `failed to read file ..., incompatible header` 之类的错误 | 标准库是用另一个 `lean` 编译的。重新运行 `cubical/build.sh`。 |
| 编辑器报关于 `Prop`、`Eq` 或 `Init` 的错 | 它用的是普通 Lean 工具链。检查 `lean-toolchain` 文件和 `lean --version`。 |
| `elan: command not found` | 把 `~/.elan/bin` 加进 `PATH`，或者开一个新终端。 |
| `make` 因内存不足挂掉 | 少开几个并行任务：`make -j2 -C build/release`。 |

### 卸载

删掉 `~/.cubical-lean` 和克隆下来的仓库，再运行 `elan toolchain uninstall cubical`。
