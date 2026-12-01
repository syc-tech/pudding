const byId = id => document.getElementById(id);
const form = document.querySelector("form");
const endpoint = "/api/plugins/movies";
let state;

function fill(select, options) {
  select.replaceChildren(...options.map(({ key, label }) => new Option(label, key)));
}

function showSource() {
  const creating = byId("source").value === "create";
  byId("existingField").hidden = creating;
  byId("createField").hidden = !creating;
  byId("create").required = creating;
  byId("create").disabled = !creating;
  byId("existing").disabled = creating;
  byId("save").disabled = !creating && byId("existing").options.length === 0;
}

function display(data) {
  state = data;
  fill(byId("movie"), data.movies.options);
  byId("movie").value = data.movie;
  byId("current").textContent = data.currentTitle;
  const options = data.title.options;
  fill(byId("existing"), options ?? []);
  if (options?.some(option => option.key === data.currentTitle)) byId("existing").value = data.currentTitle;
  byId("sourceField").hidden = options == null || !data.title.canCreate;
  byId("source").value = data.title.canCreate && !options?.length ? "create" : "existing";
  byId("create").value = "";
  showSource();
}

async function request(url, init, success = "") {
  byId("movie").disabled = true;
  byId("save").disabled = true;
  byId("status").textContent = "";
  try {
    const response = await fetch(url, init);
    if (!response.ok) throw new Error(await response.text());
    display(await response.json());
    byId("status").textContent = success;
  } catch (error) {
    if (state) {
      byId("movie").value = state.movie;
      showSource();
    }
    byId("status").textContent = error.message;
  } finally {
    byId("movie").disabled = false;
  }
}

byId("movie").onchange = () => request(endpoint + "?movie=" + encodeURIComponent(byId("movie").value));
byId("source").onchange = showSource;
form.onsubmit = event => {
  event.preventDefault();
  const origin = byId("source").value;
  request(endpoint, {
    method: "POST",
    headers: { "Content-Type": "application/json", "X-Pudding-Action": "movies" },
    body: JSON.stringify({
      movie: state.movie, revision: state.revision,
      title: { origin, value: byId(origin).value }
    })
  }, "Title saved.");
};
request(endpoint);
